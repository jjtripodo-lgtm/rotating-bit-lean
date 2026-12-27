# What memory reveals about a rotating bit

John Tripodo · 27 December 2026

[Read the paper](RotatingBit.pdf) · [LaTeX source](RotatingBit.tex) · [Lean companion](https://github.com/jjtripodo-lgtm/rotating-bit-lean/tree/main)

A finite quantum memory receives a uniformly random axis and a fair sign. After any word in a dense rotation alphabet, a single binary detector must reproduce the signed projection onto a reference axis. How much information about the axis must the memory reveal? We reduce arbitrary finite Kraus devices to one measurement on the original memory and give matching unitary constructions. Below the Clifford threshold, the minimum accessible information and the minimum Holevo information coincide with a finite optimization over subset sizes. One level below the threshold, the exact-response minimum converges to 0.6761135 bits, whereas it vanishes at the threshold. For a fixed alphabet of adjacent rotations and a common average state, we also determine the exact memory dimension at every deadline. At any fixed error strictly between zero and one half, the logarithm of the required dimension has the same order as the distance a positive rotation word can reach at that deadline, capped by the number of axes.


## Provenance and scope

The text was primarily AI-generated under John Tripodo’s direction. No part of the paper has been checked and understood by a human. AI review and Lean checks cover different aspects of the work. The companion maps the five main results to nine Lean statements and lists the limits of the formalization.

Copyright © 2026 John Tripodo. The paper and its source are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The Lean companion on the main branch has its own Apache 2.0 license.
