# When the first prime cluster has uniquely largest span and when a later cluster exceeds it

## Original statement

Arrange the primes in increasing order. For a positive integer $d$, split the list precisely at the gaps greater than $d$. Each maximal block is a cluster. Its span is its last prime minus its first, with span $0$ for a singleton. Number the clusters from $1$.

For $d=2,4,6$ the first cluster has span $5,21,87$, respectively. Every later cluster has span at most $2,16,78$, respectively. Thus the first cluster is the unique maximizer in each case.

For $d=10$ the initial span is $111$. A later cluster runs from $331$ to $467$, with span $136$.

## Source or original work

Jwalin Bhatt recorded the comparisons and gave further details in the entries on smaller gap limits and on the gap limit ten.

## Definitions and assumptions

For each limit, start a new partition of the primes. The span always counts the difference between endpoints.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Jwalin Bhatt on the span of a maximal cluster of consecutive primes with gaps at most eight

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A400/A400690.seq

Paper 6b2f5474fe0c2a492ddaa624 / 6 / root

SHA-256: 36c4c684b47f761de7518e72f2d2dd63b60b8e686940832e029ffb54d06aaa44

Jwalin Bhatt, OEIS A400690, revision twenty six, lines five, seven and eight, initial spans and bounds for three smaller limits and the comparison at ten.

%N A400690 Span of the n-th maximal cluster of primes with consecutive gaps at most 8.
%C A400690 Whether a later cluster has span >111 remains unresolved here. The Hardy-Littlewood prime-tuples conjecture predicts later clusters with span at least 188, based on an admissible pattern with gaps at most 8. Later spans are even, so equality with the initial span is impossible.
%C A400690 For jump limits 2, 4 and 6, the initial spans 5, 21 and 87 are provably unique maxima since every later cluster has span at most 2, 16 and 78, respectively.
%C A400690 For limit 10, the initial span 111 is exceeded by the cluster 331 to 467, with span 136.
