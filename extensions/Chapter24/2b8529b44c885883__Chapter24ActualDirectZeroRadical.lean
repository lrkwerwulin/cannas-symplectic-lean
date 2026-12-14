import CannasHarness.Chapter24ActualDirectOrbitAtlas
import CannasHarness.Chapter24ActualLevelRadicalLinear
import CannasHarness.Chapter24NativeCompactFreeOrbitVertical

/-! Cannas §24.3: the literal original zero-level pullback has exactly
the original G orbit tangent as its radical, and this is precisely the
kernel of the actual direct projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectZeroRadical
open Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction Ch24ActualDirectOrbitAtlas
open Ch24ActualFreeActionSlice Ch24ActualLevelRadicalLinear Ch24NativeCompactFreeOrbitVertical

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

local notation "P" => NativeDirectZeroLevel μ
local notation "S" => NativeDirectZeroLevelModel D E
local notation "F" => NativeDirectOrbitModel D E
local notation "A" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "AQ" => actualDirectOrbitChartedSpace ψ w μ hm hFree
local notation "geo" => actual_directZeroLevel_inclusion_geometry ψ w μ hm hFree
local notation "a" => actualDirectZeroLevelSmoothAction ψ w μ hm hFree
local notation "q" => actualDirectOrbitProjection ψ w μ hm hFree
local notation "j" => (Subtype.val : P → M)
local notation "IS" => 𝓘(ℝ,S)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,D →L[ℝ] ℝ)

omit [CompactSpace G] [T2Space M] in
/-- The same actual pullback along the original zero-level inclusion. -/
def actualDirectZeroForm :
    letI := A
    Form S P 2 := by
  letI := A
  exact Form.pullback (E := S) j w.form

local notation "Ω" => actualDirectZeroForm ψ w μ hm hFree
local notation "gen" => nativeActionSliceGenerator a

omit [CompactSpace G] [T2Space M] in
theorem actual_directZeroForm_eval (p : P) (u v : S) :
    letI := A
    Form.eval₂ Ω p u v = Form.eval₂ w.form (j p)
      (mfderiv IS IE j p u) (mfderiv IS IE j p v) := by
  letI := A
  change (w.form (j p)) (fun i ↦ mfderiv IS IE j p (![u,v] i)) =
    (w.form (j p)) ![mfderiv IS IE j p u,mfderiv IS IE j p v]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [CompactSpace G] [T2Space M] in
/-- Actual ambient Hamilton equation on the derivative of the
actual lifted orbit, with the original component and sign. -/
theorem actual_directZeroLevel_generator_pairing (p : P) (X : D) (v : E) :
    letI := A
    let B : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv IE IR μ (j p)
    B v X = Form.eval₂ w.form (j p) (mfderiv IS IE j p (gen p X)) v := by
  letI := A
  let ev := ContinuousLinearMap.apply ℝ ℝ X
  have hev : ContMDiff IR 𝓘(ℝ,ℝ) ∞ ev := ev.contMDiff
  have hd := mfderiv_comp (I := IE) (I' := IR) (I'' := 𝓘(ℝ,ℝ)) (j p)
    (hev.mdifferentiableAt (by simp)) (hm.smooth.mdifferentiableAt (by simp))
  rw [ev.mfderiv_eq] at hd
  exact (DFunLike.congr_fun hd v).symm.trans
    ((hm.hamiltonian X (j p) v).trans (congrArg (fun u : E ↦ Form.eval₂ w.form (j p) u v)
      (actual_directZeroLevelAction_generator ψ w μ hm hFree X p).symm))

omit [CompactSpace G] [T2Space M] in
theorem actual_directZeroForm_radical (p : P) :
    letI := A
    {u : S | ∀ v : S, Form.eval₂ Ω p u v = 0} = range (gen p) := by
  letI := A
  let J : S →L[ℝ] E := mfderiv IS IE j p
  let B : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv IE IR μ (j p)
  have hn : ∀ u : E, (∀ v : E, (w.form (j p)) ![u,v] = 0) → u = 0 :=
    w.isSymplectic.2.2 (j p)
  let Ωp : E [⋀^Fin 2]→L[ℝ] ℝ := w.form (j p)
  have h := native_pullback_radical_eq_generator_range Ωp hn J B (gen p)
    ((geo).2.2.2 p).1 ((geo).2.2.2 p).2 (actual_directZeroLevel_rank ψ w μ hm hFree p)
    (actual_directZeroLevel_generator_pairing ψ w μ hm hFree p)
  ext u
  rw [← h]
  exact forall_congr' (fun v ↦ eq_iff_iff.mp (congrArg (fun x : ℝ ↦ x = 0)
    (actual_directZeroForm_eval ψ w μ hm hFree p u v)))

theorem actual_directOrbitProjection_mfderiv_comp_generator (p : P) :
    letI := A
    letI := AQ
    ((mfderiv IS IF q p : S →L[ℝ] F).comp (gen p)) = 0 := by
  letI := A
  letI : IsManifold IS ∞ P := actual_directZeroLevel_isManifold ψ w μ hm hFree
  exact native_compactFreeOrbitProjection_mfderiv_comp_generator a
    (actual_directZeroLevelAction_free ψ w μ hm hFree) p

theorem actual_directOrbitProjection_radical_eq_vertical (p : P) :
    letI := A
    letI := AQ
    let J : S →L[ℝ] F := mfderiv IS IF q p
    {u : S | ∀ v : S, Form.eval₂ Ω p u v = 0} = (J.ker : Set S) := by
  letI := A
  letI := AQ
  letI : IsManifold IS ∞ P := actual_directZeroLevel_isManifold ψ w μ hm hFree
  dsimp only
  rw [actual_directZeroForm_radical ψ w μ hm hFree p]
  have h := native_compactFreeOrbitProjection_mfderiv_ker a
    (actual_directZeroLevelAction_free ψ w μ hm hFree) p
  exact congrArg (fun V : Submodule ℝ S ↦ (V : Set S)) h.symm

#print axioms actualDirectZeroForm
#print axioms actual_directZeroForm_eval
#print axioms actual_directZeroLevel_generator_pairing
#print axioms actual_directZeroForm_radical
#print axioms actual_directOrbitProjection_mfderiv_comp_generator
#print axioms actual_directOrbitProjection_radical_eq_vertical
end CannasHarness.Smooth.Ch24ActualDirectZeroRadical

