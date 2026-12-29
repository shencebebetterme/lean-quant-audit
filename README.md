# Lean deployment audit

Can a column that passes today's adjacent-pair test change under another packing?
For signed weights `[127, 1, 127, 1]`, both original pair sums are 128. Pairing
the two 127s together and activating only those lanes at 255 changes their sum from
64,770 to 32,767. This project checks U8 × S8 projections for **every pairing**,
then derives a schedule-independent two-pass repair.

The [top-level theorem](DeploymentAudit/Plan.lean) accepts a normalized projection
fan-out and its stored replacement. It proves centered dot-product equality
with independent lane orders, 32-bit addition and a shared sparse activation
Gather. [The optimality proof](DeploymentAudit/Split.lean) minimizes the sum of
absolute changes to primary weights. The supported model and implementation
boundaries are in the Lean modules.

Install Lean 4.35.0 via Elan and run the following offline checks.

```sh
lake build
lake env lean tests/Examples.lean
lake env lean tests/Audit.lean
lake env leanchecker DeploymentAudit Main
```
