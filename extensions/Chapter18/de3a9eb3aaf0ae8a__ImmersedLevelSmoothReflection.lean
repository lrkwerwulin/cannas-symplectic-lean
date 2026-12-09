import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Lemma 18.11 needs smoothness in the actual regular-level atlas,
not merely after its inclusion in the ambient manifold. For a subtype
with an injective tangent inclusion, split that derivative between
canonical charts and apply the ordinary inverse function theorem.
This builds a true local smooth readout of the lift, using the exact
derivative-based immersion predicate of the book project. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch18ImmersedLevel

variable {E V F M P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace P] [ChartedSpace F P]
  {L : Set M} [ChartedSpace V L] [IsManifold 𝓘(ℝ,V) ∞ L]

local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IF" => 𝓘(ℝ,F)

/-- A map to the actual subtype manifold is smooth at a point
whenever its ambient realization is smooth there and the subtype
inclusion is smooth with injective derivative at its image. -/
theorem contMDiffAt_subtype_of_ambient_immersion
    (f : P → L) (p : P)
    (hI : ContMDiffAt IV IE ∞ (Subtype.val : L → M) (f p))
    (hInj : Injective (mfderiv IV IE (Subtype.val : L → M) (f p)))
    (hF : ContMDiffAt IF IE ∞ ((Subtype.val : L → M) ∘ f) p) :
    ContMDiffAt IF IV ∞ f p := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let i : L → M := Subtype.val
  let q := f p
  let c := chartAt V q
  let d := chartAt E (i q)
  let a := c q
  have hc : q ∈ c.source := mem_chart_source V q
  have hda : i q ∈ d.source := mem_chart_source E (i q)
  have ha : a ∈ c.target := c.map_source hc
  have hca : c.symm a = q := c.left_inv hc
  have hcMd : c.MDifferentiable IV IV := mdifferentiable_chart q
  have hdMd : d.MDifferentiable IE IE := mdifferentiable_chart (i q)
  have hC : ContMDiffAt IV IV ∞ c.symm a :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IV) q) ha
  have hD : ContMDiffAt IE IE ∞ d (i q) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) (i q)) hda
  let H : V → E := d ∘ i ∘ c.symm
  have hIC : ContMDiffAt IV IE ∞ (i ∘ c.symm) a := hI.comp_of_eq hC hca
  have hH : ContDiffAt ℝ ∞ H a :=
    (hD.comp_of_eq hIC (congrArg i hca)).contDiffAt
  let C : V →L[ℝ] V := mfderiv IV IV c.symm a
  let B : V →L[ℝ] E := mfderiv IV IE i q
  let D : E →L[ℝ] E := mfderiv IE IE d (i q)
  let A : V →L[ℝ] E := D.comp (B.comp C)
  have hi' : HasMFDerivAt IV IE i (c.symm a) B := by
    change HasMFDerivAt IV IE i (c.symm a) (mfderiv IV IE i q)
    rw [hca]
    exact (hI.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd' : HasMFDerivAt IE IE d ((i ∘ c.symm) a) D := by
    change HasMFDerivAt IE IE d (i (c.symm a)) (mfderiv IE IE d (i q))
    rw [hca]
    exact (hD.mdifferentiableAt (by simp)).hasMFDerivAt
  have hC' : HasMFDerivAt IV IV c.symm a C :=
    (hcMd.mdifferentiableAt_symm ha).hasMFDerivAt
  have hH' : HasFDerivAt H A a :=
    (hd'.comp a (hi'.comp a hC')).hasFDerivAt
  have hA : Injective A :=
    (hdMd.mfderiv_injective hda).comp (hInj.comp (hcMd.symm.mfderiv_injective ha))
  obtain ⟨T₀,hT₀⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  let T : E →L[ℝ] V := T₀.toContinuousLinearMap
  have hTA : T.comp A = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro x
    change T₀ (A x) = x
    exact DFunLike.congr_fun hT₀ x
  let G : V → V := T ∘ H
  have hG : ContDiffAt ℝ ∞ G a := T.contDiff.contDiffAt.comp a hH
  let I₀ := ContinuousLinearEquiv.refl ℝ V
  have hG' : HasFDerivAt G (I₀ : V →L[ℝ] V) a := by
    change HasFDerivAt G (ContinuousLinearMap.id ℝ V) a
    rw [← hTA]
    exact T.hasFDerivAt.comp a hH'
  have hOrder : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hG.toOpenPartialHomeomorph G hG' hOrder
  have he : a ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hG' hOrder
  have hInv : ContDiffAt ℝ ∞ e.symm (G a) := hG.to_localInverse hG' hOrder
  let g : P → V := T ∘ d ∘ i ∘ f
  have hT : ContDiff ℝ ∞ T := T.contDiff
  have hg : ContMDiffAt IF IV ∞ g p :=
    hT.contDiffAt.contMDiffAt.comp p (hD.comp p hF)
  have hg₀ : g p = G a := by
    change T (d (i q)) = T (d (i (c.symm a)))
    rw [hca]
  have hhg : ContMDiffAt IF IV ∞ (e.symm ∘ g) p := hInv.contMDiffAt.comp_of_eq hg hg₀
  have hhg₀ : (e.symm ∘ g) p = a := by
    change e.symm (g p) = a
    rw [hg₀]
    exact e.left_inv he
  have hRead : ContMDiffAt IF IV ∞ (c.symm ∘ e.symm ∘ g) p := hC.comp_of_eq hhg hhg₀
  have hf : ContinuousAt f p := tendsto_subtype_rng.mpr hF.continuousAt
  have hcoord : ContinuousAt ((c : L → V) ∘ f) p := (c.continuousAt hc).comp hf
  apply hRead.congr_of_eventuallyEq
  filter_upwards [hf.preimage_mem_nhds (c.open_source.mem_nhds hc),
    hcoord.preimage_mem_nhds (e.open_source.mem_nhds he)] with z hz hze
  change f z ∈ c.source at hz
  change c (f z) ∈ e.source at hze
  have hz' : g z = e (c (f z)) := by
    change T (d (i (f z))) = T (d (i (c.symm (c (f z)))))
    rw [c.left_inv hz]
  change f z = c.symm (e.symm (g z))
  rw [hz',e.left_inv hze,c.left_inv hz]

end CannasHarness.Smooth.Ch18ImmersedLevel
