# OddOrder source provenance

The 686 Lean modules in this directory are taken from
[yawara/odd-order](https://github.com/yawara/odd-order) at commit
`ba8ec35982ceecbd31ca987cbe0cee30477f4883` (2026-11-05), by Yawara Ishida.
They are distributed under the Apache License 2.0, whose full text is in
[LICENSE](LICENSE), copied unchanged from upstream.

They are the import closure of `OddOrder.FeitThompson`,
`OddOrder.Isaacs.Ch05_Transfer.Main` and
`OddOrder.Isaacs.Ch10_MoreTransfer.Yoshida`, not the whole upstream library,
and keep their upstream module names and paths. `OddOrder.FeitThompson` proves
the Feit–Thompson theorem that every finite group of odd order is solvable.
`OddOrder.Isaacs.Ch05_Transfer.Main` proves Frobenius's normal p-complement
theorem, and `OddOrder.Isaacs.Ch10_MoreTransfer.Yoshida` proves Yoshida's
transfer theorem. The development imports these three modules directly.

Upstream pins Lean and Mathlib `v4.35.0`, as this project does. Every file is
copied unchanged, with its upstream header where it has one.

Upstream states that nearly all of its Lean code was written by AI agents and
that the Lean kernel checks every proof.
