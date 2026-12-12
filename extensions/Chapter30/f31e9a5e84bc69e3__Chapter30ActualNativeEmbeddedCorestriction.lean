import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A narrow native entrance to the original embedded-level comparison.
It does not import the historical circle-flow or regular-level atlas
aggregates. Construct and use the actual ambient IFT left inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {F E K Z M X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ F] in
private theorem book_native_chart_inverse_derivative_center (z : Z) :
    HasMFDerivAt IF IF (extChartAt IF z).symm (extChartAt IF z z)
      (ContinuousLinearMap.id ℝ F) := by
  let e := extChartAt IF z
  have hz : e z ∈ e.target := e.map_source (mem_extChartAt_source z)
  have hd := ((contMDiffOn_extChartAt_symm (n := ∞) z _ hz).contMDiffAt
    ((isOpen_extChartAt_target z).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mfderivWithin_range_extChartAt_symm (I := IF) (x := z)
  change (mfderivWithin IF IF e.symm (range IF) (e z) : F →L[ℝ] F) =
    ContinuousLinearMap.id ℝ F at h
  rw [ModelWithCorners.range_eq_univ IF, mfderivWithin_univ] at h
  exact h ▸ hd.hasMFDerivAt

/-- The native derivative-injective immersion supplies a smooth ambient
left inverse near the specified point, not an assumed smooth lift. -/
theorem book_native_immersion_ambient_smooth_left_germ (i : Z → M)
    (hi : ContMDiff IF IE ∞ i) (z : Z)
    (hDI : Injective (show F →L[ℝ] E from mfderiv IF IE i z)) :
    ∃ r : M → Z, r (i z)=z ∧ ContMDiffAt IE IF ∞ r (i z) ∧
      ∀ᶠ y in 𝓝 z, r (i y)=y := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let p := i z
  let e := extChartAt IF z
  let c := extChartAt IE p
  let u := e z
  let D : F →L[ℝ] E := mfderiv IF IE i z
  let L : E →L[ℝ] F := D.toLinearMap.leftInverse.toContinuousLinearMap
  have hLD : L.comp D=ContinuousLinearMap.id ℝ F :=
    ContinuousLinearMap.ext (fun v => D.toLinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr hDI) v)
  have hz : z∈e.source := mem_extChartAt_source z
  have hu : u∈e.target := e.map_source hz
  have hZ : e.symm u=z := e.left_inv hz
  have he : ContMDiffAt IF IF ∞ e.symm u :=
    (contMDiffOn_extChartAt_symm z u hu).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds hu)
  have hc : ContMDiffAt IE IE ∞ c p :=
    contMDiffAt_extChartAt (I := IE) (x := p)
  have hc' : ContMDiffAt IE IE ∞ c (i (e.symm u)) := by rw [hZ]; exact hc
  let P : F→F := L ∘ c ∘ i ∘ e.symm
  have hP : ContDiffAt ℝ ∞ P u :=
    (L.contMDiff.contMDiffAt.comp u (hc'.comp u (hi.contMDiffAt.comp u he))).contDiffAt
  have hID : HasMFDerivAt IF IE i (e.symm u) D := by
    rw [hZ]
    exact (hi.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcD : HasMFDerivAt IE IE c (i (e.symm u)) (ContinuousLinearMap.id ℝ E) := by
    rw [hZ]
    exact (mfderiv_extChartAt_self (I := IE) (x := p)) ▸ (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) u := by
    have h : HasFDerivAt P (L.comp ((ContinuousLinearMap.id ℝ E).comp
        (D.comp (ContinuousLinearMap.id ℝ F)))) u :=
      (L.hasFDerivAt.hasMFDerivAt.comp u
        (hcD.comp u (hID.comp u (book_native_chart_inverse_derivative_center z)))).hasFDerivAt
    change HasFDerivAt P (ContinuousLinearMap.id ℝ F) u
    rwa [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp,hLD] at h
  have hStrict := hP.hasStrictFDerivAt' hD (by simp)
  let a := hStrict.toOpenPartialHomeomorph P
  have ha : u∈a.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hPu : P u=L (c p) := congrArg (fun x : Z => L (c (i x))) hZ
  have haP : a.symm (L (c p))=u := hPu ▸ a.left_inv ha
  let r : M→Z := e.symm ∘ a.symm ∘ L ∘ c
  have hR : r p=z := by
    change e.symm (a.symm (L (c p)))=z
    rw [haP,hZ]
  have hA : ContMDiffAt IF IF ∞ a.symm (L (c p)) :=
    hPu ▸ (hP.to_localInverse hD (by simp)).contMDiffAt
  have he' : ContMDiffAt IF IF ∞ e.symm (a.symm (L (c p))) := by rw [haP]; exact he
  have hr : ContMDiffAt IE IF ∞ r p :=
    he'.comp p (hA.comp p (L.contMDiff.contMDiffAt.comp p hc))
  refine ⟨r,hR,hr,?_⟩
  have hNear : ∀ᶠ y in 𝓝 z, e y∈a.source :=
    (continuousAt_extChartAt (I:=IF) z) (a.open_source.mem_nhds ha)
  filter_upwards [(isOpen_extChartAt_source z).mem_nhds hz,hNear] with y hy hya
  change e.symm (a.symm (L (c (i y))))=y
  have hEq : a (e y)=L (c (i y)) := by
    change L (c (i (e.symm (e y))))=L (c (i y))
    rw [e.left_inv hy]
  rw [←hEq,a.left_inv hya,e.left_inv hy]

variable [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace K X]
local notation "IX" => 𝓘(ℝ,K)

/-- A smooth map whose range lies in an actual embedded immersion
factors smoothly into the original domain, with its existing atlas. -/
theorem book_native_embedded_corestriction (i : Z→M) (hi : ContMDiff IF IE ∞ i)
    (hInj : ∀ z,Injective (show F→L[ℝ]E from mfderiv IF IE i z))
    (he : IsEmbedding i) (f : X→M) (hf : ContMDiff IX IE ∞ f)
    (hRan : range f ⊆ range i) :
    ∃ q : X→Z, ContMDiff IX IF ∞ q ∧ ∀ x,i (q x)=f x := by
  classical
  let q (x : X) := (hRan (mem_range_self x)).choose
  have hq (x : X) : i (q x)=f x := (hRan (mem_range_self x)).choose_spec
  have hqc : Continuous q := he.isInducing.continuous_iff.mpr (by
    rw [show i ∘ q=f from funext hq]
    exact hf.continuous)
  refine ⟨q,?_,hq⟩
  intro x
  obtain ⟨r,_,hr,hR⟩ := book_native_immersion_ambient_smooth_left_germ i hi (q x) (hInj (q x))
  rw [hq] at hr
  have h := hr.comp x hf.contMDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(hqc.continuousAt (x:=x)).eventually hR] with y hy
  exact (show r (i (q y))=q y from hy).symm.trans (congrArg r (hq y))

variable [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ,K) ∞ X] [T2Space M]

/-- Two compact native embedded presentations of one literal subset
are compared by the actual unique smooth change of parametrization.
Neither an image atlas nor smoothness of the inverse is postulated. -/
theorem book_native_coincident_closed_embedding_diffeomorph [CompactSpace Z] [CompactSpace X]
    (i : ClosedSubmanifold F Z E M) (j : ClosedSubmanifold K X E M)
    (hR : range i.inclusion=range j.inclusion) :
    ∃ u : Diffeomorph IF IX Z X ∞, (∀ z,j.inclusion (u z)=i.inclusion z) ∧
      ∀ x,i.inclusion (u.symm x)=j.inclusion x := by
  have hi := i.closedEmbedding.1.1
  have hj := j.closedEmbedding.1.1
  have ei := (hi.continuous.isClosedEmbedding i.closedEmbedding.2.1).isEmbedding
  have ej := (hj.continuous.isClosedEmbedding j.closedEmbedding.2.1).isEmbedding
  obtain ⟨f,hf,hF⟩ := book_native_embedded_corestriction j.inclusion hj j.closedEmbedding.1.2 ej
    i.inclusion hi hR.le
  obtain ⟨g,hg,hG⟩ := book_native_embedded_corestriction i.inclusion hi i.closedEmbedding.1.2 ei
    j.inclusion hj hR.ge
  have hgf (z : Z) : g (f z)=z := ei.injective ((hG (f z)).trans (hF z))
  have hfg (x : X) : f (g x)=x := ej.injective ((hF (g x)).trans (hG x))
  exact ⟨⟨⟨f,g,hgf,hfg⟩,hf,hg⟩,hF,hG⟩

#print axioms book_native_immersion_ambient_smooth_left_germ
#print axioms book_native_embedded_corestriction
#print axioms book_native_coincident_closed_embedding_diffeomorph
end CannasHarness.Smooth.Ch30NativeChern
