# A label capacity bound at six exposed residues

This is the allocation rule inherited by the row 4499 replay. The compression, scale and error estimates of the parent calculation are hypotheses. The replay uses no forced residues after the initial ten.

## Majorant

Use the six exposed positions and the residual valuation state n of the parent. A label with modulus M has g = gcd(M,6), f = M/(g q^j), and load 3/q^j when f divides n. Here q is the largest prime in M and j its exponent. Labels of type g = 2 occupy one parity and labels of type g = 6 occupy a single residue. Their total active loads are X and Y. Put G(t) = max(t−1,0), A = G(X), B = G(Y) and C = G(X+Y)−A−B. We have C ≥ 0, A+C ≤ X and B+C ≤ Y. These inequalities follow directly from the formula for G and its unit Lipschitz bound.

Use any nonnegative coefficients a_i, b_j, c_ij whose respective totals are A, B and C and which satisfy

    a_i + sum_j c_ij ≤ x_i
    b_j + sum_i c_ij ≤ y_j

where x_i and y_j are individual active loads. At a position let I and J denote the parity and singleton labels present there. Then

    G(sum_{i in I} x_i + sum_{j in J} y_j)
      ≤ sum_{i in I} a_i + sum_{j in J} b_j + sum_{i in I,j in J} c_ij.

Indeed the right side starts at G(X+Y) when all labels are present. Each removed label costs at most its own load. If the retained load exceeds one this gives the desired inequality by subtraction, and otherwise nonnegativity suffices. This permits arbitrary allocation subject to the two capacity constraints. The implementation first spends A and B on the retained labels in order of decreasing load over f. It then allocates C greedily on pairs of remaining capacities. Any unspent solo amounts fit on the omitted labels. After assigning them the total capacity left on each side is at least C minus the already paired amount. Remaining capacities can therefore be matched by greedy transport on the complete bipartite graph.

At alignment the summed unweighted right side is 3A+B+C, exactly the unweighted price in these units. Multiply by the compressed weight at each position. A parity coefficient now contributes the sum of the weights of three positions. A singleton coefficient contributes its position weight. An interaction contributes that position weight only if the parity agrees. Untracked solo and interaction mass is bounded by the corresponding shell maximum with the agreement condition dropped. This relaxes the upper bound. Each weight lies between zero and one. Subtraction from the aligned price gives nonnegative deductions term by term.

Powers sharing (g,f) have identical activation, so group each such family before allocation. To justify this step divide the family coefficient proportionally among the powers and interaction coefficients proportionally in both indices. The individual capacity inequalities hold. With other families fixed, the resulting expression is linear in the fractions sent to each position by any one family, with the same fractions in all states where it occurs. Its maximum is attained by sending the entire family to a single position. This proves the rule used by the program even when a putative cover uses different phases for different powers.

## Finite verification

The program uses the new bound at 11, 13, 17, 19 and 23 only. It takes a maximum with previous deductions for the same prime. The states n up to forty billion use the original rounded lower probabilities, triple loads through exponent five and positive primality certificates in high.h. The omitted parity load is penalized twice, as in the parent. A newly added singleton cannot reduce the true gap because its marginal contribution is bounded by the marginal at the aligned heavy position. Of the three marginals of a parity label, one is paid for by alignment and the other two are bounded by its load. Hence the penalty suffices before the majorant is applied. Unused states have nonnegative true gaps. The divisor cutoff and the finite number of retained labels impose no restriction on a cover.

At scale 2^42 including the price factor 1/12, the masses A and B+C are rounded down separately in each state. Retained solo and paired shares are rounded down. Within each of the two totals the remainder uses the shellwise best position or parity. This is conservative because for fixed retained assignments each exact share earns at least the shellwise minimum rebate, and distributing any fractional remainder at this minimum only decreases the rebate. The penalty is rounded up. The search software uses the original six-position assignment maximum and projects excess smooth charges at GM = 2520. The weighted test is enabled earlier in the tree. Its weight is constant in each forced search. The pre-geometry threshold is 160762/10^6. Selection of a smaller number of conditional tests can only leave more branches unproved.
