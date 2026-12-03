import HannaCertificate
import HannaGenerating
import Lean.Util.CollectAxioms
open Lean Elab Command

/- Audit every declaration owned by a submitted or supplementary mathematical module,
including private proofs, compiler-generated equation theorems and definitions. -/
run_cmd do
  let env ← getEnv
  let modules := #[`HannaCertificate, `HannaRecurrence, `HannaPrefix, `HannaEndpoint,
    `HannaWeight, `HannaTail, `HannaConvergence, `HannaUnscale, `HannaSource,
    `HannaTheorem, `HannaFormalExp, `HannaGenerating]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut rows := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod do continue
    if info matches .axiomInfo _ then
      unless info.isUnsafe do throwError "unexpected safe axiom declaration {name}"
      logInfo m!"UNSAFE-COMPILER-DECL | {mod} | {name} | {info.type}"
    rows := rows.push (mod, name, (info matches .thmInfo _), info.isUnsafe)
    counts := counts.insert mod (counts.getD mod 0 + 1)
  for mod in modules do
    unless counts.contains mod do throwError "unexamined module {mod}"
  for (mod, name, theoremDecl, unsafeDecl) in rows.qsort (fun a b => a.2.1.toString < b.2.1.toString) do
    let ax ← Lean.collectAxioms name
    for a in ax do
      unless (unsafeDecl && !theoremDecl) || allowed.contains a do throwError "unexpected axiom {a} in {name}"
    logInfo m!"AX | {mod} | {if theoremDecl then "theorem" else if unsafeDecl then "unsafe implementation" else "safe declaration"} | {name} | {ax}"
  logInfo m!"PASS | {rows.size} declarations | {modules.size} mathematical modules"

#check @Hanna.Formal.expAt_coeff
#check @Hanna.generating_iff_source
#check @Hanna.generating_iff_coefficients
#check @Hanna.existsUnique_generating
#check @Hanna.hanna_limit
#check @Hanna.limit_of_generating
#print axioms HannaCertificate.prefix_bound
#print axioms Hanna.generating_iff_source
#print axioms Hanna.existsUnique_generating
#print axioms Hanna.limit_of_generating

-- Elaborate all five OEIS specializations from their defining exponential hypothesis.
section
open Hanna
private abbrev Statement (q : ℝ) := ∀ a : ℕ → ℝ,
  PowerSeries.mk a = Formal.expAt (exponent q a) →
  ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => a n/(q^n*(n.factorial:ℝ)^2))
      Filter.atTop (nhds L) ∧ 0 < L ∧ 1/(4*q) ≤ L ∧ L ≤ 7/(4*q) ∧
      ∀ n : ℕ, 64 ≤ n → |L-a n/(q^n*(n.factorial:ℝ)^2)| ≤ 50/(q*(n:ℝ))
example : Statement 1 := fun _ => limit_of_generating (by norm_num)
example : Statement 2 := fun _ => limit_of_generating (by norm_num)
example : Statement 3 := fun _ => limit_of_generating (by norm_num)
example : Statement 4 := fun _ => limit_of_generating (by norm_num)
example : Statement 5 := fun _ => limit_of_generating (by norm_num)
end
