import CannasHarness.CodexAIGCChapter26CylinderEndpointCore
import CannasHarness.CodexAIGCSelectedStatements

/-!
# Smooth real-cylinder pullback and its endpoint difference

Cannas da Silva §7.1, printed p. 42, frozen PDF p. 50:b008–b009.
The fixed-time pullbacks have genuinely joint smoothness in time and space.
The ordinary de Rham-class claim uses the existing global cylinder primitive,
not a pointwise or endpoint alone claim.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth.Ch26InvariantExtension
namespace CannasHarness.Smooth.Ch07Isotopy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,ℝ × E)

def timeSlice (H : ℝ × M → M) (t : ℝ) : M → M := fun q ↦ H (t,q)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeSlice_smooth (H : ℝ × M → M) (hH : ContMDiff IC I₀ ∞ H) (t : ℝ) :
    ContMDiff I₀ I₀ ∞ (timeSlice H t) := by
  let j : M → ℝ × M := fun q ↦ (t,q)
  have hj : ContMDiff I₀ IC ∞ j := contMDiff_const.prodMk contMDiff_id
  change ContMDiff I₀ I₀ ∞ (H ∘ j)
  exact ContMDiff.comp (f := j) (g := H) hH hj

private theorem cylinder_chart_smoothAt (H : ℝ × M → M) (hH : ContMDiff IC I₀ ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContMDiffAt IX I₀ ∞ (fun z : ℝ × E ↦ H (z.1,(chartAt E p).symm z.2)) (t,y) := by
  let e := chartAt E p
  have hj : ContMDiffAt IX IC ∞ (fun z : ℝ × E ↦ (z.1,e.symm z.2)) (t,y) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt.prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy).comp
        (t,y) (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt)
  exact hH.contMDiffAt.comp (t,y) hj

private theorem space_chart_smoothAt (H : ℝ × M → M) (hH : ContMDiff IC I₀ ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContMDiffAt I₀ I₀ ∞ (timeSlice H t ∘ (chartAt E p).symm) y := by
  have hc : ContMDiffAt I₀ I₀ ∞ (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  exact (timeSlice_smooth H hH t).contMDiffAt.comp y hc

private theorem nativeSlice_inChart {k : ℕ} (H : ℝ × M → M) (hH : ContMDiff IC I₀ ∞ H)
    (α : Form E M k) (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    (Form.pullback (E := E) (F := E) (timeSlice H t) α).inChart p y =
      nativeEuclideanPullback (timeSlice H t ∘ (chartAt E p).symm) α y := by
  let c := chartAt E p
  have hc : ContMDiffAt I₀ I₀ ∞ c.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have L := mfderiv_comp (f := c.symm) (g := timeSlice H t) y
    ((timeSlice_smooth H hH t).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  change (mfderiv I₀ I₀ (timeSlice H t ∘ c.symm) y : E →L[ℝ] E) =
    (mfderiv I₀ I₀ (timeSlice H t) (c.symm y)).comp (mfderiv I₀ I₀ c.symm y) at L
  apply ContinuousAlternatingMap.ext
  intro v
  change (α (timeSlice H t (c.symm y))) (fun i ↦
      (mfderiv I₀ I₀ (timeSlice H t) (c.symm y)) (mfderiv I₀ I₀ c.symm y (v i))) =
    (α (timeSlice H t (c.symm y))) (fun i ↦ mfderiv I₀ I₀ (timeSlice H t ∘ c.symm) y (v i))
  exact congrArg (fun A : E →L[ℝ] E ↦ (α (timeSlice H t (c.symm y))) (A ∘ v)) L.symm

set_option backward.isDefEq.respectTransparency false in
/-- The full, noncentral chart coefficient equals the horizontal cylinder pullback. -/
theorem timeSlice_pullback_inChart {k : ℕ} (H : ℝ × M → M) (hH : ContMDiff IC I₀ ∞ H)
    (α : Form E M k) (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    (Form.pullback (E := E) (F := E) (timeSlice H t) α).inChart p y =
      cylinderHorizontal (chartCylinderPullback (E := E) (D := E) H α p) t y := by
  rw [nativeSlice_inChart H hH α p t hy]
  let c := chartAt E p
  let K : ℝ × E → M := fun z ↦ H (z.1,c.symm z.2)
  let J : E → ℝ × E := fun z ↦ (t,z)
  let j : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hJ : HasFDerivAt J j y := (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have Jd : mfderiv I₀ IX J y = j := by rw [mfderiv_eq_fderiv]; exact hJ.fderiv
  have hK : MDifferentiableAt IX I₀ K (J y) :=
    (cylinder_chart_smoothAt H hH p t hy).mdifferentiableAt (by simp)
  have L := mfderiv_comp (f := J) (g := K) y hK hJ.differentiableAt.mdifferentiableAt
  change (mfderiv I₀ I₀ (K ∘ J) y : E →L[ℝ] E) = (mfderiv IX I₀ K (t,y)).comp (mfderiv I₀ IX J y) at L
  rw [Jd] at L
  apply ContinuousAlternatingMap.ext
  intro v
  change (α (H (t,c.symm y))) (fun i ↦ mfderiv I₀ I₀ (K ∘ J) y (v i)) =
    (α (H (t,c.symm y))) (fun i ↦ mfderiv IX I₀ K (t,y) (j (v i)))
  exact congrArg (fun A : E →L[ℝ] E ↦ (α (H (t,c.symm y))) (A ∘ v)) L

/-- Pulling back along a jointly smooth cylinder gives an actual jointly
smooth family of forms, in every spatial chart and on every time set. -/
theorem timeSlice_pullback_isSmoothFamily {k : ℕ} (H : ℝ × M → M)
    (hH : ContMDiff IC I₀ ∞ H) (α : Form E M k) (hα : α.IsSmooth) (s : Set ℝ) :
    Form.IsSmoothFamily (fun t ↦ Form.pullback (E := E) (F := E) (timeSlice H t) α) s := by
  intro p
  let L : ((ℝ × E) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)
  have h := L.contDiff.comp_contDiffOn (chartCylinderPullback_smoothOn H hH α hα p)
  apply (h.mono (Set.prod_mono (Set.subset_univ s) (Set.Subset.refl _))).congr
  rintro ⟨t,y⟩ hy
  exact timeSlice_pullback_inChart H hH α p t hy.2

theorem timeSlice_pullback_isSmooth {k : ℕ} (H : ℝ × M → M)
    (hH : ContMDiff IC I₀ ∞ H) (α : Form E M k) (hα : α.IsSmooth) (t : ℝ) :
    (Form.pullback (E := E) (F := E) (timeSlice H t) α).IsSmooth := by
  intro p
  have hJ : ContDiffOn ℝ ∞ (fun y : E ↦ (t,y)) (chartAt E p).target :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact (timeSlice_pullback_isSmoothFamily H hH α hα univ p).comp hJ
    (fun y hy ↦ ⟨mem_univ t,hy⟩)

theorem timeSlice_pullback_isClosed {k : ℕ} (H : ℝ × M → M)
    (hH : ContMDiff IC I₀ ∞ H) (α : Form E M k) (hα : α.IsSmooth)
    (hc : α.IsClosed) (t : ℝ) : (Form.pullback (E := E) (F := E) (timeSlice H t) α).IsClosed := by
  intro p y hy
  let c := chartAt E p
  have ht : ∀ᶠ z in 𝓝 y, z ∈ c.target := c.open_target.mem_nhds hy
  have hEq : (Form.pullback (E := E) (F := E) (timeSlice H t) α).inChart p =ᶠ[𝓝 y]
      nativeEuclideanPullback (timeSlice H t ∘ c.symm) α :=
    ht.mono (fun z hz ↦ nativeSlice_inChart H hH α p t hz)
  have hF : ∀ᶠ z in 𝓝 y, ContMDiffAt I₀ I₀ ∞ (timeSlice H t ∘ c.symm) z :=
    ht.mono (fun _ hz ↦ space_chart_smoothAt H hH p t hz)
  rw [extDerivWithin, fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  change extDeriv ((Form.pullback (E := E) (F := E) (timeSlice H t) α).inChart p) y = 0
  rw [hEq.extDeriv_eq]
  exact euclideanPullback_extDeriv_zero α hα hc (space_chart_smoothAt H hH p t hy) hF

set_option backward.isDefEq.respectTransparency false in
/-- Endpoint differences are ordinary exact forms in every spatial chart,
with the actual global Bochner primitive from the existing cylinder proof. -/
theorem timeSlice_pullback_cohomologous [FiniteDimensional ℝ E] {k : ℕ}
    (H : ℝ × M → M) (hH : ContMDiff IC I₀ ∞ H) (α : Form E M (k+1))
    (hα : α.IsSmooth) (hc : α.IsClosed) (a b : ℝ) :
    Form.Cohomologous (Form.pullback (E := E) (F := E) (timeSlice H b) α) (Form.pullback (E := E) (F := E) (timeSlice H a) α) := by
  let β := manifoldCylinderPrimitive (E := E) H α a b
  refine ⟨β, manifoldCylinderPrimitive_smooth H hH α hα a b, ?_⟩
  intro p y hy
  let c := chartAt E p
  let A := chartCylinderPullback (E := E) (D := E) H α p
  let K : ℝ × E → M := fun z ↦ H (z.1,c.symm z.2)
  have hNy : ∀ᶠ z in 𝓝 y, z ∈ c.target := c.open_target.mem_nhds hy
  have hz (t : ℝ) : extDeriv A (t,y) = 0 := by
    have hnear : ∀ᶠ z : ℝ × E in 𝓝 (t,y), z.2 ∈ c.target :=
      continuous_snd.continuousAt.preimage_mem_nhds hNy
    exact euclideanPullback_extDeriv_zero (f := K) α hα hc
      (cylinder_chart_smoothAt H hH p t hy)
      (hnear.mono fun z hz ↦ cylinder_chart_smoothAt H hH p z.1 hz)
  have hd := cylinder_closed_local_endpoint_difference c.open_target A
    (chartCylinderPullback_smoothOn H hH α hα p) a b hy hz
  have he : Form.inChart β p =ᶠ[𝓝 y] (fun z ↦ ∫ t in a..b, cylinderVertical A t z) :=
    hNy.mono (fun z hz ↦ manifoldCylinderPrimitive_inChart H hH α hα a b p hz)
  have hre : extDerivWithin (Form.inChart β p) c.target y = extDeriv (Form.inChart β p) y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  rw [hre, he.extDeriv_eq, hd]
  rw [← timeSlice_pullback_inChart H hH α p b hy, ← timeSlice_pullback_inChart H hH α p a hy]
  ext v
  rfl

end CannasHarness.Smooth.Ch07Isotopy
