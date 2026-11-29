# Voronovskaja's Theorem (1932) for Bernstein Operators (Lean 4)

A standalone, sorry-free Lean 4 (`v4.35.0-rc2`) formalization proving `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators` from [`FormalConjectures/Paper/VoronovskajaTypeFormula.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Paper/VoronovskajaTypeFormula.lean).

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```
