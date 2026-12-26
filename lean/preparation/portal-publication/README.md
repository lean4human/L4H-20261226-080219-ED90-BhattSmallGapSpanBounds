# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    When the first prime cluster has uniquely largest span and when a later cluster exceeds it

## Original statement

    Arrange the primes in increasing order. For a positive integer $d$, split the list precisely at the gaps greater than $d$. Each maximal block is a cluster. Its span is its last prime minus its first, with span $0$ for a singleton. Number the clusters from $1$.
    
    For $d=2,4,6$ the first cluster has span $5,21,87$, respectively. Every later cluster has span at most $2,16,78$, respectively. Thus the first cluster is the unique maximizer in each case.
    
    For $d=10$ the initial span is $111$. A later cluster runs from $331$ to $467$, with span $136$.

## Source or original work

    Jwalin Bhatt recorded the comparisons and gave further details in the entries on smaller gap limits and on the gap limit ten.

## Definitions and assumptions

    For each limit, start a new partition of the primes. The span always counts the difference between endpoints.
