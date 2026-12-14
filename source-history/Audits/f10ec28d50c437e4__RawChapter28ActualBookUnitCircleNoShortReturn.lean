import CannasHarness.Chapter28ActualBookCompactUniformPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28NativeRealActionNoShortReturn
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCompactUniformPhase

local notation "IR" => 𝓘(ℝ,ℝ)

/-- A real test with nonzero initial speed: the actual translation
never returns even on the uniform local native window. -/
theorem raw_actual_translation_no_short_return_native (p : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ h : ℝ, 0 < h → h < ε → h+q ≠ q := by
  let φ : ℝ × ℝ → ℝ := fun tq ↦ tq.1 + tq.2
  have hs : ContDiff ℝ ∞ φ := contDiff_fst.add contDiff_snd
  have hS := hs.contMDiff
  rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod] at hS
  have hz (q : ℝ) : φ (0,q)=q := zero_add q
  have ha (s t q : ℝ) : φ (s+t,q)=φ (s,φ (t,q)) := add_assoc s t q
  obtain ⟨ε,hε,U,hU,hp,_,hW⟩ := exists_nativeRealAction_true_no_short_return φ hS hz ha p
  refine ⟨ε,hε,U,hU,hp,fun q hq h hh ht he ↦ ?_⟩
  have hx : 1+q=q := ((hW q hq h hh ht).1.mp he) 1
  linarith

section Original
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- A single actual phase in the original chosen direction tests every
point of the original compact carrier. -/
theorem raw_actual_book_compact_single_phase_fixed_readout (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ m : ℕ, 1 < m ∧ ∀ q : M,
      actualBookCircleRestrictedAction z (actualBookUnitCircleClock (1/(m:ℝ)),q) = q ↔
        ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q := by
  obtain ⟨m,hm,h⟩ := exists_actualBookUnitCircle_compact_uniform_finite_phase z hAct
  refine ⟨m,hm,fun q ↦ ?_⟩
  exact Iff.of_eq (congrArg (fun P : Set M ↦ q ∈ P) (h m le_rfl))
end Original

#print axioms raw_actual_translation_no_short_return_native
#print axioms raw_actual_book_compact_single_phase_fixed_readout
