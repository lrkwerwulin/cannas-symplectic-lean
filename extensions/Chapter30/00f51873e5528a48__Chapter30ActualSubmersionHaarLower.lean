import CannasHarness.Chapter30ActualHaarLocalSubmersionNull

/-! A positive uniform lower bound, not just null-set control:
a genuine submersion admits a complementary IFT box. Forward
Jacobian distortion is bounded on the actual chart patch. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter Topology Metric MeasureTheory Measure
open scoped ContDiff ENNReal NNReal
namespace CannasHarness.Smooth.Ch30RegularPositivity
open Ch30BookCircle

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- The actual source chart supplies a measurable lower bound on every
Borel test in one target neighborhood of a regular source point. The
constant may depend on the point and the two Haar normalizations. -/
theorem actual_submersion_haar_uniform_lower
    (g : E → F) (V : Set E) (hV : IsOpen V) (x : E) (hx : x∈V)
    (hg : ContDiffOn ℝ ∞ g V) (hD : Surjective (fderiv ℝ g x))
    (κ : Measure E) [κ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure] :
    ∃ (A : Set F) (W : Set E), IsOpen A ∧ g x∈A ∧ IsOpen W ∧ x∈W ∧ W⊆V ∧ A⊆g '' W ∧
      ∃ c : ℝ≥0∞, 0<c ∧ c<⊤ ∧
        ∀ N : Set F, MeasurableSet N → N⊆A → c * ν N ≤ κ (W ∩ g ⁻¹' N) := by
  let D := fderiv ℝ g x
  let K := LinearMap.ker D.toLinearMap
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hD
  let B : E→L[ℝ]K := (ContinuousLinearMap.snd ℝ F K).comp L.toContinuousLinearMap
  let T : E→F×K := fun y => (g y,B (y-x))
  let Q : E→E := L.symm ∘ T
  have hgx : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hV.mem_nhds hx)
  have hB : ContDiff ℝ ∞ (fun y : E => B (y-x)) := by
    simpa only [map_sub] using B.contDiff.sub (contDiff_const (c:=B x))
  have hT : ContDiffAt ℝ ∞ T x := hgx.prodMk hB.contDiffAt
  have hQ : ContDiffAt ℝ ∞ Q x := L.symm.contDiff.contDiffAt.comp x hT
  have hDg : HasFDerivAt g D x := (hgx.differentiableAt (by simp)).hasFDerivAt
  have hDB : HasFDerivAt (fun y => B (y-x)) B x := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B x)
  have hDL : D.prod B=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    exact Prod.ext (hL y).symm rfl
  have hDT : HasFDerivAt T L.toContinuousLinearMap x := hDL ▸ hDg.prodMk hDB
  let Id : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hDI : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=Id.toContinuousLinearMap := by
    ext y
    exact L.symm_apply_apply y
  have hDQ : HasFDerivAt Q Id.toContinuousLinearMap x :=
    hDI ▸ L.symm.toContinuousLinearMap.hasFDerivAt.comp x hDT
  have hStrict := hQ.hasStrictFDerivAt' hDQ (by simp)
  let a := hQ.toOpenPartialHomeomorph Q hDQ (by simp)
  have hxa : x∈a.source := hQ.mem_toOpenPartialHomeomorph_source hDQ (by simp)
  have hA : (a : E→E) = Q := rfl
  have hTwo : ENNReal.ofReal |Id.toContinuousLinearMap.det| < ((2 : ℝ≥0):ℝ≥0∞) := by
    change ENNReal.ofReal |(ContinuousLinearMap.id ℝ E).det| < _
    simp [ContinuousLinearMap.det]
  have hEv := addHaar_image_le_mul_of_det_lt κ Id.toContinuousLinearMap hTwo
  obtain ⟨d,hd,hEst⟩ :=
    (hEv.and self_mem_nhdsWithin : ∀ᶠ d : ℝ≥0 in 𝓝[>] 0, _ ∧ d∈Ioi 0).exists
  obtain ⟨J,hJ,hApprox⟩ := hStrict.approximates_deriv_on_nhds (Or.inr hEst)
  obtain ⟨O,hOJ,hO,hxO⟩ := _root_.mem_nhds_iff.mp hJ
  let W := a.source ∩ O ∩ V
  have hW : IsOpen W := (a.open_source.inter hO).inter hV
  have hxW : x∈W := ⟨⟨hxa,hxO⟩,hx⟩
  have hWa : W⊆a.source := fun _ hy => hy.1.1
  have hWJ : W⊆J := fun _ hy => hOJ hy.1.2
  have hWQ : IsOpen (Q '' W) := hA ▸ a.isOpen_image_of_subset_source hW hWa
  have hProd : IsOpen (L '' (Q '' W)) := L.toHomeomorph.isOpenMap _ hWQ
  have hQL (y : E) : L (Q y)=T y := L.apply_symm_apply (T y)
  have hCenter : (g x,(0:K))∈L '' (Q '' W) := by
    refine ⟨Q x,mem_image_of_mem Q hxW,?_⟩
    rw [hQL]
    simp [T]
  obtain ⟨A,C,hAo,hAx,hCo,hC0,hRect⟩ := mem_nhds_prod_iff'.mp (hProd.mem_nhds hCenter)
  obtain ⟨r,hr,hRC⟩ := Metric.isOpen_iff.mp hCo 0 hC0
  let R := ball (0:K) r
  have hR0 : (0:K)∈R := mem_ball_self hr
  let κK : Measure K := addHaar
  letI : κK.IsAddHaarMeasure := inferInstance
  let κP : Measure (F×K) := ν.prod κK
  letI : κP.IsAddHaarMeasure := inferInstance
  letI : (κ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map κ
  let k := addHaarScalarFactor (κ.map L) κP
  have hk : 0<k := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hK : 0<κK R := isOpen_ball.measure_pos κK ⟨0,hR0⟩
  have hKfin : κK R<⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:K) r).measure_lt_top
  let c : ℝ≥0∞ := (k:ℝ≥0∞)*κK R/2
  have hc : 0<c := ENNReal.div_pos (ENNReal.mul_pos (by exact_mod_cast hk.ne') hK.ne').ne' (by simp)
  have hcfin : c<⊤ := ENNReal.div_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hKfin).ne (by simp)
  refine ⟨A,W,hAo,hAx,hW,hxW,inter_subset_right,?_,c,hc,hcfin,?_⟩
  · intro t ht
    have h : (t,(0:K))∈L '' (Q '' W) := hRect ⟨ht,hC0⟩
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := h
    exact ⟨y,hy,(congrArg Prod.fst ((hQL y).symm.trans he))⟩
  · intro N hNm hNA
    let S := W∩g ⁻¹' N
    have hSub : L ⁻¹' (N×ˢR) ⊆ Q '' S := by
      intro u hu
      have hMem : L u∈L '' (Q '' W) := hRect ⟨hNA hu.1,hRC hu.2⟩
      obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hMem
      have he' : Q y=u := L.injective he
      have hv : T y∈N×ˢR := by rw [←hQL y,he']; exact hu
      exact ⟨y,⟨hy,hv.1⟩,he'⟩
    have hMass : κ (L ⁻¹' (N×ˢR)) = (k:ℝ≥0∞)*κK R*ν N := by
      rw [←Measure.map_apply L.continuous.measurable (hNm.prod isOpen_ball.measurableSet),
        isAddLeftInvariant_eq_smul (κ.map L) κP,Measure.smul_apply]
      change (k:ℝ≥0∞)*((ν.prod κK) (N×ˢR))=_
      rw [Measure.prod_prod]
      ac_rfl
    have hVBound : (k:ℝ≥0∞)*κK R*ν N≤2*κ S :=
      hMass ▸ (measure_mono hSub).trans (hd S Q (hApprox.mono_set (fun _ h => hWJ h.1)))
    calc
      c * ν N = ((k:ℝ≥0∞)*κK R*ν N)/2 := by simp only [c,div_eq_mul_inv]; ac_rfl
      _ ≤ κ S := (ENNReal.div_le_iff_le_mul (by simp) (by simp)).2 (by simpa [mul_comm] using hVBound)

#print axioms actual_submersion_haar_uniform_lower
end CannasHarness.Smooth.Ch30RegularPositivity
