import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff
namespace CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage

variable {E P V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate in the spatial direction of the single genuine
ambient product. This is the actual partial native Euclidean derivative,
without selecting charts on the compact measured carrier. -/
def actualAmbientSpatialDerivative (F:E×P→V) (q:E×P) : E→L[ℝ]V :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ E P)

theorem actualAmbientSpatialDerivative_contDiffOn (F:E×P→V)
    {U:Set E} {W:Set P} (hU:IsOpen U) (hW:IsOpen W)
    (hF:ContDiffOn ℝ ∞ F (U×ˢW)) :
    ContDiffOn ℝ ∞ (actualAmbientSpatialDerivative F) (U×ˢW) :=
  (hF.fderiv_of_isOpen (hU.prod hW) (by simp)).clm_comp contDiffOn_const

theorem actualAmbientSpatialDerivative_hasFDerivAt (F:E×P→V)
    {U:Set E} {W:Set P} (hU:IsOpen U) (hW:IsOpen W)
    (hF:ContDiffOn ℝ ∞ F (U×ˢW)) {x:E} (hx:x∈U) {p:P} (hp:p∈W) :
    HasFDerivAt (fun y:E↦F (y,p)) (actualAmbientSpatialDerivative F (x,p)) x := by
  have hx' : (x,p)∈U×ˢW := ⟨hx,hp⟩
  have hJ : HasFDerivAt (fun y:E↦(y,p)) (ContinuousLinearMap.inl ℝ E P) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
  have hD := ((hF (x,p) hx').contDiffAt ((hU.prod hW).mem_nhds hx')).differentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  exact hD.hasFDerivAt.comp x hJ

variable {G:Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ:Measure G) [IsFiniteMeasure μ]

/-- The actual open-domain ambient average admits the integral of its
actual spatial derivative. The parameter may be any compact measured
carrier mapped continuously into the ambient normed parameter window.
Only local smoothness and local domination are used. -/
theorem hasFDerivAt_actualEmbeddedCompactParameterAverage
    (ι:G→P) (hι:Continuous ι) (F:E×P→V)
    {U:Set E} {W:Set P} (hU:IsOpen U) (hW:IsOpen W) (hιW:∀g:G,ι g∈W)
    (hF:ContDiffOn ℝ ∞ F (U×ˢW)) {x:E} (hx:x∈U) :
    HasFDerivAt (fun y:E↦∫g, F (y,ι g) ∂μ)
      (∫g,actualAmbientSpatialDerivative F (x,ι g) ∂μ) x := by
  let D := actualAmbientSpatialDerivative F
  let R (q:E×G) : E×P := (q.1,ι q.2)
  let f (q:E×G) := F (R q)
  let d (q:E×G) := D (R q)
  let S : Set (E×G) := U×ˢ(univ:Set G)
  have hR : Continuous R := continuous_fst.prodMk (hι.comp continuous_snd)
  have hMap : MapsTo R S (U×ˢW) := fun q hq↦⟨hq.1,hιW q.2⟩
  have hf : ContinuousOn f S := hF.continuousOn.comp hR.continuousOn hMap
  have hd : ContinuousOn d S :=
    (actualAmbientSpatialDerivative_contDiffOn F hU hW hF).continuousOn.comp hR.continuousOn hMap
  let K₀ : Set (E×G) := ({x}:Set E)×ˢ(univ:Set G)
  have hK : IsCompact K₀ := isCompact_singleton.prod isCompact_univ
  have hKS : K₀⊆S := fun _ hq↦⟨(mem_singleton_iff.mp hq.1).symm ▸ hx,hq.2⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hd.mono hKS)
  let N : Set (E×G) := S∩(fun q↦‖d q‖) ⁻¹' {b:ℝ | b<B+1}
  have hN : IsOpen N := hd.norm.isOpen_inter_preimage (hU.prod isOpen_univ)
    (isOpen_lt continuous_id continuous_const)
  have hKN : K₀⊆N := fun q hq↦⟨hKS hq,(hB q hq).trans_lt (lt_add_one B)⟩
  obtain ⟨A,A',hA,_hA',hxA,hgA,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN hKN
  have hAU : A∩U∈𝓝 x := inter_mem (hA.mem_nhds (hxA (mem_singleton _))) (hU.mem_nhds hx)
  have hb (y:E) (hy:y∈A∩U) (g:G) : ‖d (y,g)‖≤B+1 := by
    have he : (y,g)∈N := hprod ⟨hy.1,hgA (mem_univ _)⟩
    exact (show ‖d (y,g)‖<B+1 from he.2).le
  have hiF (y:E) (hy:y∈U) : Integrable (fun g:G↦f (y,g)) μ := by
    have hc : ContinuousOn (fun g:G↦f (y,g)) univ :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _↦⟨hy,mem_univ _⟩)
    exact (continuousOn_univ.mp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable (fun g:G↦d (x,g)) μ := by
    have hc : ContinuousOn (fun g:G↦d (x,g)) univ :=
      hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _↦⟨hx,mem_univ _⟩)
    exact (continuousOn_univ.mp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change HasFDerivAt (fun y:E↦∫g, f (y,g) ∂μ) (∫g, d (x,g) ∂μ) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=A∩U) (bound:=fun _↦B+1) hAU
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hiF y hy).aestronglyMeasurable
  · exact hiF x hx
  · exact hiD.aestronglyMeasurable
  · exact Eventually.of_forall (fun g y hy↦hb y hy g)
  · exact integrable_const _
  · exact Eventually.of_forall (fun g y hy↦actualAmbientSpatialDerivative_hasFDerivAt F hU hW
      hF hy.2 (hιW g))

section AllOrders

variable (ι:G→P) (hι:Continuous ι)
  {U:Set E} {W:Set P} (hU:IsOpen U) (hW:IsOpen W) (hιW:∀g:G,ι g∈W)

include hι hU hW hιW

private theorem actualEmbeddedCompactParameterAverage_contDiffOn_nat (n:ℕ) :
    ∀ {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (F:E×P→V), ContDiffOn ℝ ∞ F (U×ˢW) →
        ContDiffOn ℝ n (fun x:E↦∫g, F (x,ι g) ∂μ) U := by
  induction n with
  | zero =>
    intro V _ _ _ F hF
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx↦(hasFDerivAt_actualEmbeddedCompactParameterAverage μ ι hι F hU hW hιW hF
      hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro V _ _ _ F hF
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    have hD (x:E) (hx:x∈U) :=
      hasFDerivAt_actualEmbeddedCompactParameterAverage μ ι hι F hU hW hιW hF hx
    refine ⟨(fun x hx↦(hD x hx).differentiableAt.differentiableWithinAt),by simp,?_⟩
    exact (ih (actualAmbientSpatialDerivative F) (actualAmbientSpatialDerivative_contDiffOn F hU hW hF)).congr
      (fun x hx↦(hD x hx).fderiv)

/-- The true compact measured average of a locally smooth single
ambient family is smooth to all orders. This does not require spatial
finite dimensionality, a global extension, a normalized measure, or a
manifold chart on the actual parameter carrier. -/
theorem actualEmbeddedCompactParameterAverage_contDiffOn [CompleteSpace V]
    (F:E×P→V) (hF:ContDiffOn ℝ ∞ F (U×ˢW)) :
    ContDiffOn ℝ ∞ (fun x:E↦∫g, F (x,ι g) ∂μ) U :=
  contDiffOn_infty.mpr (fun n↦actualEmbeddedCompactParameterAverage_contDiffOn_nat μ ι hι hU hW hιW n F hF)

end AllOrders

#print axioms actualAmbientSpatialDerivative_hasFDerivAt
#print axioms hasFDerivAt_actualEmbeddedCompactParameterAverage
#print axioms actualEmbeddedCompactParameterAverage_contDiffOn
end CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage
