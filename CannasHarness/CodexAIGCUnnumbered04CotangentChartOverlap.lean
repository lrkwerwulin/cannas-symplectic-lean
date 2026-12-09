import CannasHarness.CodexAIGCUnnumbered04CotangentChartForms

/-!
# Canonical cotangent form throughout an induced bundle chart

Cannas da Silva §§2.2–2.4 and §4.2 (printed p. 23, PDF p. 31,
cannas-lsg-2006:p000031:b015–b018). Transition maps preserve the
tautological coordinate form locally; the ordinary pullback formula
for the exterior derivative then transports the canonical two-form.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth
open scoped ContDiff Manifold
open Filter Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "V₀" => CotangentModel E
local notation "T₀" => CotangentBundle E M
local notation "I₀" => 𝓘(ℝ, CotangentModel E)

/-- In every fixed induced cotangent chart, the actual canonical two-form pulls back
by the inverse chart to the constant form throughout its target. -/
theorem canonicalCotangentForm_inCotangentChart (a : T₀)
    {z : V₀} (hz : z ∈ (chartAt V₀ a).target) :
    Form.inChart (canonicalCotangentForm (E := E) (M := M)) a z =
      generatingCoordinateOmega E := by
  let hM : IsManifold I₀ ∞ T₀ := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,E)) (F := E →L[ℝ] ℝ)
      (E := CotangentFiber E M)
  let C := chartAt V₀ a
  let b := C.symm z
  let D := chartAt V₀ b
  let τ : V₀ → V₀ := D ∘ C.symm
  have hC (x : V₀) (hx : x ∈ C.target) :
      ContMDiffAt I₀ I₀ ∞ C.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I₀) a) hx
  have hD (x : T₀) (hx : x ∈ D.source) :
      ContMDiffAt I₀ I₀ ∞ D x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I₀) b) hx
  have hbs : b ∈ D.source := mem_chart_source _ _
  have hτ (x : V₀) (hx : x ∈ C.target) (hx' : C.symm x ∈ D.source) :
      ContDiffAt ℝ ∞ τ x :=
    ((hD _ hx').comp x (hC x hx)).contDiffAt
  have hchain (x : V₀) (hx : x ∈ C.target) (hx' : C.symm x ∈ D.source) :
      fderiv ℝ τ x =
        (mfderiv I₀ I₀ D (C.symm x)).comp (mfderiv I₀ I₀ C.symm x) := by
    have h := mfderiv_comp x ((hD _ hx').mdifferentiableAt (by simp))
      ((hC x hx).mdifferentiableAt (by simp))
    change (mfderiv I₀ I₀ τ x : V₀ →L[ℝ] V₀) = _ at h
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hev : ∀ᶠ x in 𝓝 z, x ∈ C.target ∧ C.symm x ∈ D.source := by
    have h₁ : ∀ᶠ x in 𝓝 z, x ∈ C.target := C.open_target.mem_nhds hz
    have h₂ : ∀ᶠ x in 𝓝 z, C.symm x ∈ D.source :=
      (hC z hz).continuousAt (D.open_source.mem_nhds hbs)
    exact h₁.and h₂
  have hlocal : (fun x ↦ (generatingCoordinateTheta E (τ x)).compContinuousLinearMap
      (fderiv ℝ τ x)) =ᶠ[𝓝 z] generatingCoordinateTheta E := by
    filter_upwards [hev] with x hx
    have h₁ := tautologicalForm_inCotangentChart b (D.map_source hx.2)
    have h₂ := tautologicalForm_inCotangentChart a hx.1
    have hd : D.symm (τ x) = C.symm x := D.left_inv hx.2
    have hdt : MDifferentiableAt I₀ I₀ D.symm (τ x) :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I₀) b)
        (D.map_source hx.2) : ContMDiffAt I₀ I₀ ∞ D.symm (τ x)).mdifferentiableAt (by simp)
    have hτd : MDifferentiableAt I₀ I₀ τ x :=
      (hτ x hx.1 hx.2).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.mdifferentiableAt
    have he : D.symm ∘ τ =ᶠ[𝓝 x] C.symm := by
      have hh : ∀ᶠ w in 𝓝 x, C.symm w ∈ D.source :=
        (hC x hx.1).continuousAt (D.open_source.mem_nhds hx.2)
      filter_upwards [hh] with w hw
      exact D.left_inv hw
    have hdf :
        (mfderiv I₀ I₀ D.symm (τ x)).comp (fderiv ℝ τ x) =
          (mfderiv I₀ I₀ C.symm x : V₀ →L[ℝ] V₀) := by
      have hh := he.mfderiv_eq (I := I₀) (I' := I₀)
      change (mfderiv I₀ I₀ (D.symm ∘ τ) x : V₀ →L[ℝ] V₀) = _ at hh
      have hc := mfderiv_comp x hdt hτd
      rw [mfderiv_eq_fderiv (f := τ)] at hc
      exact hc.symm.trans hh
    change Form.inChart (tautologicalForm (E := E) (M := M)) b (τ x) =
      generatingCoordinateTheta E (τ x) at h₁
    rw [← h₁, ← h₂]
    ext w
    change tautologicalForm (D.symm (τ x))
      (fun i ↦ mfderiv I₀ I₀ D.symm (τ x) (fderiv ℝ τ x (w i))) =
      tautologicalForm (C.symm x) (fun i ↦ mfderiv I₀ I₀ C.symm x (w i))
    exact congrArg₂ (fun p : T₀ ↦ fun w : Fin 1 → V₀ ↦ tautologicalForm p w) hd
      (funext fun i ↦ congrArg (fun L : V₀ →L[ℝ] V₀ ↦ L (w i)) hdf)
  have hω : (generatingCoordinateOmega E).compContinuousLinearMap (fderiv ℝ τ z) =
      generatingCoordinateOmega E := by
    conv_lhs => rw [generatingCoordinateOmega_eq_neg_extDeriv (τ z)]
    have h := extDeriv_pullback (generatingCoordinateTheta E).differentiableAt
      (hτ z hz hbs) (by simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out : (2 : ℕ∞ω) ≤ ∞))
    have h' := hlocal.extDeriv_eq
    rw [h] at h'
    rw [generatingCoordinateOmega_eq_neg_extDeriv z]
    exact (congrArg Neg.neg h')
  have hb := canonicalCotangentForm_inOwnChart_atCenter (E := E) b
  change (canonicalCotangentForm b).compContinuousLinearMap (mfderiv I₀ I₀ C.symm z) = _
  rw [hb]
  exact (show _ = (generatingCoordinateOmega E).compContinuousLinearMap (fderiv ℝ τ z) by
    rw [hchain z hz hbs]
    rfl).trans hω

#print axioms canonicalCotangentForm_inCotangentChart
end CannasHarness.Smooth
