import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A native smooth left inverse germ from the resident Euclidean
inverse theorem, using the actual extended charts at both points.
Only the original function's actual differential is inverted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter
open scoped ContDiff Manifold

variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)

/-- In the true native charts the actual derivative is an
isomorphism. The Euclidean inverse theorem gives a smooth native
left inverse on the neighborhood germ of the original map. -/
theorem book_actual_native_local_smooth_left_inverse
    (f : X → Y) (x : X) (e : E ≃L[ℝ] F)
    (hf : ContMDiffAt IX IY ∞ f x)
    (he : HasMFDerivAt IX IY f x (e : E →L[ℝ] F)) :
    ∃ g : Y → X, ContMDiffAt IY IX ∞ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  let a := extChartAt IX x
  let b := extChartAt IY (f x)
  let c : E → F := b ∘ f ∘ a.symm
  have hc₀ : ContDiffWithinAt ℝ ∞ c (range IX) (a x) := (contMDiffAt_iff.mp hf).2
  have hD₀ : HasFDerivWithinAt c (e : E →L[ℝ] F) (range IX) (a x) := he.2
  have hRange : range (IX : E → E) = univ := Set.range_id
  rw [hRange,contDiffWithinAt_univ] at hc₀
  rw [hRange,hasFDerivWithinAt_univ] at hD₀
  let k : F → E := hc₀.localInverse hD₀ (by simp)
  have kSmooth : ContDiffAt ℝ ∞ k (c (a x)) := hc₀.to_localInverse hD₀ (by simp)
  have kLeft : ∀ᶠ u in 𝓝 (a x), k (c u) = u :=
    (hc₀.hasStrictFDerivAt' hD₀ (by simp)).eventually_left_inverse
  have hAt : c (a x) = b (f x) :=
    congrArg (b ∘ f) (extChartAt_to_inv x)
  have hKx : k (b (f x)) = a x := hAt ▸ kLeft.self_of_nhds
  have ha₀ := contMDiffWithinAt_extChartAt_symm_range_self (I:=IX) (n:=∞) x
  rw [hRange,contMDiffWithinAt_univ] at ha₀
  have ha : ContMDiffAt IX IX ∞ a.symm (k (b (f x))) := hKx.symm ▸ ha₀
  have hb : ContMDiffAt IY IY ∞ b (f x) := contMDiffAt_extChartAt
  have hk : ContMDiffAt IY IX ∞ k (b (f x)) := hAt ▸ kSmooth.contMDiffAt
  let g : Y → X := a.symm ∘ (k ∘ b)
  refine ⟨g,ha.comp (f x) (hk.comp (f x) hb),?_⟩
  have hA : ContinuousAt a x := continuousAt_extChartAt x
  have hL : ∀ᶠ z in 𝓝 x, k (c (a z)) = a z := hA.eventually kLeft
  filter_upwards [hL,extChartAt_source_mem_nhds (I:=IX) x] with z hz hx
  have hz₀ : a.symm (a z) = z := a.left_inv hx
  have hz₁ : c (a z) = b (f z) := congrArg (b ∘ f) hz₀
  change a.symm (k (b (f z))) = z
  rw [← hz₁,hz]
  exact hz₀

section Block

variable {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The positive-first-component triangular derivative; its
inverse subtracts the same base contribution. -/
def bookActualPhaseTriangularJet (B : H →L[ℝ] V) : (V×H) ≃L[ℝ] (V×H) := by
  let f := (ContinuousLinearMap.fst ℝ V H + B.comp (ContinuousLinearMap.snd ℝ V H)).prod
    (ContinuousLinearMap.snd ℝ V H)
  let g := (ContinuousLinearMap.fst ℝ V H - B.comp (ContinuousLinearMap.snd ℝ V H)).prod
    (ContinuousLinearMap.snd ℝ V H)
  exact { f with
    invFun := g
    left_inv := by intro z; apply Prod.ext <;> simp [f,g]
    right_inv := by intro z; apply Prod.ext <;> simp [f,g]
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

theorem book_actual_phase_triangular_jet_block
    (D : (V×H) →L[ℝ] V) (h : ∀ v, D (v,0) = v) :
    (bookActualPhaseTriangularJet (D.comp (ContinuousLinearMap.inr ℝ V H)) :
      (V×H) →L[ℝ] (V×H)) = D.prod (ContinuousLinearMap.snd ℝ V H) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · change z.1 + D (0,z.2) = D z
    have hz : ((z.1,0) : V×H) + (0,z.2) = z := Prod.ext (add_zero _) (zero_add _)
    rw [← h z.1,← map_add,hz]
  · rfl

end Block
end Cannas.ActualBookNearbyFree
