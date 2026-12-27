"""Exact replay of the chirotope, bracket certificate and integer neighbour.

By default the exchange axiom (B2) is checked on symmetry-class
representatives, which keeps the run well under a second. The option
-u/--full-unreduced also sweeps every ordered pair of label triples, exactly
as the Lean predicate quantifies, and exits non-zero unless that sweep finds
the same number of basis pairs and violations as the reduced count.
"""

# Standard Library
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import sys

# First Party
from ouropen_emit import Emitter


def alternating(signs, labels):
    table = {}
    for (a, b, c), char in zip(combinations(labels, 3), signs, strict=True):
        sign = {'+': 1, '-': -1}[char]
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            table[x, y, z] = sign
            table[y, x, z] = -sign
    return lambda a, b, c: table.get((a, b, c), 0)


def terms(chi, x, a, b, c, d):
    return (chi(x, a, b) * chi(x, c, d), -chi(x, a, c) * chi(x, b, d),
            chi(x, a, d) * chi(x, b, c))


def check_axioms(e, chi, labels, triples):
    gp_total = gp_bad = 0
    for x in labels:
        for quad in combinations([p for p in labels if p != x], 4):
            gp_total += 1
            gp_bad += len(set(terms(chi, x, *quad))) == 1
    circuits = list(combinations(labels, 4))
    circuit_bad = sum(len({chi(b, c, d), -chi(a, c, d),
                           chi(a, b, d), -chi(a, b, c)}) == 1
                      for a, b, c, d in circuits)

    # Permuting y permutes the candidates up to a common sign. Swapping
    # x's tail also changes all four products by the same sign.
    classes = b2_bad = 0
    orbit = factorial(2) * factorial(3)
    for x in labels:
        for p, q in combinations([i for i in labels if i != x], 2):
            left = chi(x, p, q)
            for a, b, c in triples:
                target = left * chi(a, b, c)
                classes += 1
                if not (chi(a, p, q) * chi(x, b, c) == target or
                        chi(b, p, q) * chi(a, x, c) == target or
                        chi(c, p, q) * chi(a, b, x) == target):
                    b2_bad += orbit
    e.check('all_basis_pairs', classes * orbit == (len(triples) *
                                                   factorial(3)) ** 2)
    e.check('axioms', gp_bad == circuit_bad == b2_bad == 0)
    for key, value in [('gp_checks', gp_total), ('gp_bad', gp_bad),
                       ('circuit_checks', len(circuits)),
                       ('circuit_bad', circuit_bad), ('b2_bad', b2_bad),
                       ('b2_classes', classes), ('b2_orbit', orbit),
                       ('basis_pairs', classes * orbit)]:
        e.emit(key, value)
    return classes * orbit, b2_bad


def unreduced_exchange(chi, labels):
    """Count basis pairs and B2 violations over all ordered label triples.

    This is the Lean quantifier of SatisfiesExchangeB2 with no symmetry
    reduction: pairs with a zero base product satisfy it vacuously.
    """
    pairs = bad = 0
    for x1, x2, x3 in product(labels, repeat=3):
        left = chi(x1, x2, x3)
        if not left:
            continue
        for y1, y2, y3 in product(labels, repeat=3):
            target = left * chi(y1, y2, y3)
            if not target:
                continue
            pairs += 1
            if not (chi(y1, x2, x3) * chi(x1, y2, y3) == target or
                    chi(y2, x2, x3) * chi(y1, x1, y3) == target or
                    chi(y3, x2, x3) * chi(y1, y2, x1) == target):
                bad += 1
    return pairs, bad


def covectors(chi, labels):
    # In a composition the first nonzero coordinate wins. Associativity
    # lets us append one generator at a time to enumerate all words.
    generators = set()
    for p, q in permutations(labels, 2):
        pos = sum(1 << r for r in labels if chi(p, q, r) > 0)
        neg = sum(1 << r for r in labels if chi(p, q, r) < 0)
        generators.add((pos, neg))
    seen = {(0, 0)}
    stack = list(seen)
    while stack:
        pos, neg = stack.pop()
        vacant = ~(pos | neg)
        for a, b in generators:
            vector = (pos | (a & vacant), neg | (b & vacant))
            if vector not in seen:
                seen.add(vector)
                stack.append(vector)
    return seen


def tuple_tex(t):
    return '(' + ','.join(map(str, t)) + ')'


def classify(e, chi, labels, triples):
    edges = [(p, q) for p, q in permutations(labels, 2)
             if all(chi(p, q, r) == 1 for r in labels if r not in (p, q))]
    hull = sorted(p for p, _ in edges)
    triangles = {p: [(a, b, c) for a, b, c in triples
                     if chi(a, b, p) == chi(b, c, p) == chi(c, a, p)
                     == chi(a, b, c)] for p in labels}
    inner = [p for p in labels if triangles[p]]
    vecs = covectors(chi, labels)
    full = (1 << len(labels)) - 1
    iso = [p for p in labels if (full ^ (1 << p), 1 << p) in vecs]
    e.check('three_definitions', hull == iso == sorted(set(labels)-set(inner)))
    e.check('hull_cycle', edges == list(zip(hull, hull[1:] + hull[:1])))
    e.check('all_plus', (full, 0) in vecs)
    e.emit('hull_count', len(hull))
    e.emit('interior_count', len(inner))
    e.emit('hull_last', hull[-1])
    e.emit('covectors', len(vecs))
    for key, p in zip(('first', 'middle', 'last'), inner, strict=True):
        e.emit('inside_' + key, p)
        e.emit('triangle_' + key, tuple_tex(triangles[p][0]))
        e.emit('count_' + key, len(triangles[p]))
    return tuple(inner)


def determinant(points, a, b, c):
    (x, y), (u, v), (p, q) = points[a], points[b], points[c]
    return (u - x) * (q - y) - (v - y) * (p - x)


def factor_counts(rows, side):
    counts = Counter()
    for m, x, a, b, c, d, big, small in rows:
        pairs = ((a,b,c,d), (a,c,b,d), (a,d,b,c))
        p, q, r, t = pairs[(big, small)[side]]
        counts[tuple(sorted((x,p,q)))] += m
        counts[tuple(sorted((x,r,t)))] += m
    return counts


def certificate(e, rows, chi, neighbour, flip, labels):
    table, failures, affected = [], [], []
    for line, (m, x, a, b, c, d, big, small) in enumerate(rows, 1):
        assert m > 0 and len({x, a, b, c, d}) == 5
        assert {x, a, b, c, d} <= set(labels) and big != small
        assert big in range(3) and small in range(3)
        signs = terms(chi, x, a, b, c, d)
        assert signs.count(signs[big]) == 1 and signs[big] == -signs[small]
        mirror = terms(lambda *t: -chi(*t), x, a, b, c, d)
        assert mirror == signs
        other = terms(neighbour, x, a, b, c, d)
        if other.count(other[big]) != 1 or other[big] == other[small]:
            failures.append(line)
        pairs = ((a, b, c, d), (a, c, b, d), (a, d, b, c))
        brackets = [(tuple(sorted((x, p, q))), tuple(sorted((x, r, s))))
                    for p, q, r, s in pairs]
        if any(flip in pair for pair in brackets):
            affected.append(line)
        marks = ''.join('+' if i > 0 else '{-}' for i in signs)
        quad = tuple_tex((a, b, c, d))
        table.append(rf'{line} & {x} & ${quad}$ & \texttt{{{marks}}} & '
                     rf'$t_{big}$ & $t_{small}$ \\')
    left, right = factor_counts(rows, 0), factor_counts(rows, 1)
    e.check('bracket_cancellation', left == right)
    e.check('single_flip_breaks_forcing', failures == affected and failures)
    e.check('unit_weights', all(row[0] == 1 for row in rows))
    e.check('factor_exponents', set(left.values()) == {1, 2})
    e.emit('cert_lines', len(rows))
    e.emit('multiplicity', rows[0][0])
    e.emit('degree', sum(left.values()))
    e.emit('distinct', len(left))
    e.emit('singles', sum(m == 1 for m in left.values()))
    doubles = sorted(t for t, m in left.items() if m == 2)
    e.emit('doubles', len(doubles))
    e.emit('double_triples', ' and '.join('$'+tuple_tex(t)+'$' for t in doubles))
    e.emit('failing', len(failures))
    e.emit('failed_lines', ', '.join(map(str, failures[:-1])) +
           ' and ' + str(failures[-1]))
    size = -(-len(table) // 3)
    for k, name in enumerate(('a', 'b', 'c')):
        e.emit_table('cert_rows_' + name,
                     '\n'.join(table[k * size:(k + 1) * size]))


USAGE = """usage: compute.py [-h] [-u]

options:
  -h, --help            show this help message and exit
  -u, --full-unreduced  also sweep exchange (B2) over all ordered pairs of
                        label triples without symmetry reduction and
                        require the same counts (takes several seconds)"""


def parse_options(argv):
    """Return True when the unreduced sweep is requested.

    A hand-written parser, because argparse imports shutil for its help
    formatter and the hermetic compute sandbox refuses that import.
    """
    if any(a in ('-h', '--help') for a in argv):
        print(USAGE)
        raise SystemExit(0)
    unknown = [a for a in argv if a not in ('-u', '--full-unreduced')]
    if unknown:
        raise SystemExit('compute.py: unrecognized arguments: '
                         + ' '.join(unknown) + '\n' + USAGE)
    return bool(argv)


def main():
    full_unreduced = parse_options(sys.argv[1:])
    e = Emitter()
    _, signs = Path('data/signs.str').read_text().split()
    rows = [tuple(map(int, line.split()))
            for line in Path('data/certificate.bfp').read_text().splitlines()]
    points = [tuple(map(int, line.split()))
              for line in Path('data/near_miss.txt').read_text().splitlines()]
    labels = range(len(points))
    e.check('table_size', comb(len(labels), 3) == len(signs))
    chi = alternating(signs, labels)
    triples = list(combinations(labels, 3))
    e.emit('labels', len(labels))
    e.emit('triples', len(triples))
    e.emit('positive', signs.count('+'))
    e.emit('negative', signs.count('-'))
    minus = [t for t in triples if chi(*t) < 0]
    e.emit('minus_list', ', '.join('$'+tuple_tex(t)+'$' for t in minus))
    reduced = check_axioms(e, chi, labels, triples)
    if full_unreduced:
        full = unreduced_exchange(chi, labels)
        if full != reduced:
            raise SystemExit(f'unreduced exchange sweep {full} differs from '
                             f'the reduced count {reduced}')
        print(f'unreduced exchange sweep: {full[0]} basis pairs, '
              f'{full[1]} violations, equal to the reduced count')
    inner = classify(e, chi, labels, triples)
    determinants = {t: determinant(points, *t) for t in triples}
    e.check('general_position', all(determinants.values()))
    real_signs = ''.join('+' if det > 0 else '-' for det in determinants.values())
    neighbour = alternating(real_signs, labels)
    bad = [t for t in triples if chi(*t) != neighbour(*t)]
    e.check('interior_triple_only', bad == [inner])
    e.emit('flip', tuple_tex(inner))
    e.emit('det', determinants[inner])
    e.emit('flip_sign', chi(*inner))
    agree = len(triples) - len(bad)
    e.emit('agree', agree)
    e.emit_ratio('agreement', agree, len(triples))
    e.emit('coordinates', ', '.join(rf'${i}\colon{tuple_tex(point)}$'
                                    for i, point in enumerate(points)))
    certificate(e, rows, chi, neighbour, inner, labels)
    e.save()


if __name__ == '__main__':
    main()
