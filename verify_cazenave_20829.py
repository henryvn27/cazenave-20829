#!/usr/bin/env python3
"""Exact, dependency-free verification for arXiv:2611.03879, Conj. 2."""
from fractions import Fraction
from itertools import combinations

def check(condition, description):
    if not condition:
        raise AssertionError(description)

def determinant(matrix):
    """Bareiss fraction-free elimination. All relevant pivots are nonzero."""
    a = [row[:] for row in matrix]
    denominator = 1
    for k in range(len(a) - 1):
        pivot = a[k][k]
        check(pivot != 0, "zero pivot")
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(num, denominator)
                check(remainder == 0, "non-exact division")
            a[i][k] = 0
        denominator = pivot
    return a[-1][-1]

def verify():
    n = 11
    edges = [(i,j) for b in (0,4) for i,j in combinations(range(b,b+4),2)
             if (i,j) != (b,b+1)]
    edges += [(0,8),(8,9),(9,10),(10,4)]
    A = [[0] * n for _ in range(n)]
    for i,j in edges:
        check(i != j and A[i][j] == 0, "graph is not simple")
        A[i][j] = A[j][i] = 1
    visited, queue = {0}, [0]
    while queue:
        for j, edge in enumerate(A[queue.pop()]):
            if edge and j not in visited:
                visited.add(j)
                queue.append(j)
    check(len(visited) == n and len(edges) == 14, "graph size or connectivity")

    U = [(7,6,8,8,0,0,0,0,3,0,0), (0,0,0,0,7,6,8,8,0,0,3)]
    for s,u in enumerate(U):
        for t,v in enumerate(U):
            check(sum(x*y for x,y in zip(u,v)) == 222*(s==t), "Gram matrix")
            check(sum(u[i]*A[i][j]*v[j] for i in range(n) for j in range(n))
                  == 586*(s==t), "adjacency quadratic form")

    degrees = list(map(sum,A))
    B = [[8*A[i][j] + ((37-8*degrees[i]) if i==j else 0)
          for j in range(n)] for i in range(n)]
    minors = [determinant([row[:i] for row in B[:i]]) for i in range(1,n+1)]
    check(minors == [13,273,1373,6905,89765,1885065,9480565,47679025,
                     309654725,3451291625,2596749725], "leading principal minors")
    check(min(minors) > 0, "not positive definite")
    gap = Fraction(586,222) - (Fraction(37,8)-2)
    check(gap == Fraction(13,888) and gap > 0, "nonpositive violation bound")
    print("PASS: connected simple graph, 11 vertices and 14 edges")
    print("PASS: all 11 leading principal minors of 37I - 8L are positive")
    print("PASS: lambda_2 - (mu_1 - 2) >", gap)

if __name__ == "__main__":
    verify()
