import CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet

local notation "I₂" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

theorem bookProjectionRatioJet_radial_zero (i : Bool) (w : C2) :
    bookProjectionRatioJet i w w = 0 := by
  rw [bookProjectionRatioJet,bookAuthorRatioJet_apply,mul_comm (w (bookProjectionNum i)),sub_self,zero_div]

private theorem ratioJet_surjective_ambient (i : Bool) (w : C2) (h : w ∈ bookProjectionWindow i) :
    Surjective (bookProjectionRatioJet i w) := by
  intro b
  let u : C2 := fun j => if j = bookProjectionNum i then w (bookProjectionDen i)*b else 0
  have hd : u (bookProjectionDen i) = 0 :=
    if_neg (bookProjectionDen_ne_num i)
  have hn : u (bookProjectionNum i) = w (bookProjectionDen i)*b := if_pos rfl
  have hw : w (bookProjectionDen i) ≠ 0 := h
  refine ⟨u,?_⟩
  rw [bookProjectionRatioJet,bookAuthorRatioJet_apply,hd,hn]
  field_simp [hw]
  ring

/-- Subtract the actual radial dν derivative while preserving the ratio
jet. This derives onto on the true real kernel, not just the ambient map. -/
theorem bookProjectionRatioJet_surjective_on_real_kernel (i : Bool) (w : BookAuthorIntervalLevel)
    (hw : w.val ∈ bookProjectionWindow i) :
    Surjective (fun v : BookAuthorDiagonalKernel w.val => bookProjectionRatioJet i w.val v.val) := by
  intro b
  obtain ⟨u,hu⟩ := ratioJet_surjective_ambient i w.val hw b
  let D : C2 →L[ℝ] ℝ := fderiv ℝ bookAuthorDiagonalMoment w.val
  let t : ℝ := D u / (-4 : ℝ)
  have hD : D w.val = -4 := bookAuthorDiagonalMoment_radial w
  have hx : u - t • w.val ∈ BookAuthorDiagonalKernel w.val := by
    change D (u-t • w.val) = 0
    rw [map_sub,map_smul,hD,smul_eq_mul]
    dsimp only [t]
    ring
  refine ⟨⟨u-t • w.val,hx⟩,?_⟩
  change bookProjectionRatioJet i w.val (u-t • w.val) = b
  rw [map_sub,map_smul,bookProjectionRatioJet_radial_zero,smul_zero,sub_zero,hu]

theorem bookAuthorSphereRestrictedJet_surjective (w : BookAuthorIntervalLevel) :
    Surjective (bookAuthorSphereRestrictedJet w) := by
  intro b
  obtain ⟨i,hi⟩ : ∃ i : Bool, w.val ∈ bookProjectionWindow i := by
    rcases bookProjectionWindow_cover w.val (bookOriginalLevel_nonzero w) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let L := bookProjectionInverseChartJet i (bookProjectionRatio i w.val)
  obtain ⟨c,hc⟩ := (bookProjectionInverseChartJet_bijective i (bookProjectionRatio i w.val)).2 (b : ℂ)
  obtain ⟨v,hv⟩ := bookProjectionRatioJet_surjective_on_real_kernel i w hi c
  have h := congrArg (fun A : C2 →L[ℝ] ℂ => A v.val) (bookProjectionAmbientJet_in_window i w.val hi)
  have e : (bookAuthorSphereRestrictedJet w v : ℂ) = L (bookProjectionRatioJet i w.val v.val) := h
  exact ⟨v,e.trans ((congrArg L hv).trans hc)⟩

theorem bookProjectionRatioJet_zero_iff_complex_radial (i : Bool) (w v : C2)
    (hw : w ∈ bookProjectionWindow i) :
    bookProjectionRatioJet i w v = 0 ↔ ∃ c : ℂ, v = c • w := by
  let d := bookProjectionDen i
  let n := bookProjectionNum i
  have h0 : w d ≠ 0 := hw
  constructor
  · intro h
    have hz : (w d * v n - w n * v d) / (w d)^2 = 0 :=
      (bookAuthorRatioJet_apply d n w v).symm.trans h
    have hnz := pow_ne_zero 2 h0
    have hg0 : w d * v n - w n * v d = 0 :=
      ((div_eq_iff hnz).mp hz).trans (zero_mul _)
    have hg : w d * v n = w n * v d := sub_eq_zero.mp hg0
    let c : ℂ := v d / w d
    have hd : v d = c * w d := (div_mul_cancel₀ _ h0).symm
    have hn : v n = c * w n := by
      calc
        v n = (w d * v n) / w d := (mul_div_cancel_left₀ _ h0).symm
        _ = (w n * v d) / w d := congrArg (fun z : ℂ => z / w d) hg
        _ = c * w n := by
          unfold c
          ring
    refine ⟨c,?_⟩
    funext j
    have hcases : j = d ∨ j = n := by
      cases i <;> fin_cases j <;> simp [d,n,bookProjectionDen,bookProjectionNum]
    rcases hcases with rfl|rfl
    · exact hd
    · exact hn
  · rintro ⟨c,rfl⟩
    rw [bookProjectionRatioJet,bookAuthorRatioJet_apply]
    change (w d * (c*w n) - w n * (c*w d)) / (w d)^2 = 0
    ring

theorem bookAuthorComplexRadial_in_real_kernel (w : BookAuthorIntervalLevel) (c : ℂ) :
    c • w.val ∈ BookAuthorDiagonalKernel w.val ↔ c.re = 0 := by
  rw [bookAuthorDiagonalKernel_iff]
  have h : bookAuthorHermitian w.val (c • w.val) = c * (bookAuthorMass w.val : ℂ) := by
    calc
      bookAuthorHermitian w.val (c • w.val) =
          c * (conj (w.val 0)*w.val 0 + conj (w.val 1)*w.val 1) := by
        change conj (w.val 0)*(c*w.val 0) + conj (w.val 1)*(c*w.val 1) = _
        ring
      _ = c * (bookAuthorMass w.val : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_add]
        rfl
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hm : bookAuthorMass w.val ≠ 0 := by
    rw [bookAuthorMass_on_level w]
    exact div_ne_zero (by norm_num) Real.pi_ne_zero
  exact ⟨fun hh => (mul_eq_zero.mp hh).resolve_right hm,fun hh => by rw [hh,zero_mul]⟩

def bookAuthorPeriodRate : ℂ := ((2*Real.pi : ℝ) : ℂ) * Complex.I

def bookAuthorPeriodVertical (w : C2) : C2 := bookAuthorPeriodRate • w

theorem bookAuthorPeriodVertical_in_real_kernel (w : BookAuthorIntervalLevel) :
    bookAuthorPeriodVertical w.val ∈ BookAuthorDiagonalKernel w.val :=
  (bookAuthorComplexRadial_in_real_kernel w bookAuthorPeriodRate).mpr (by
    simp [bookAuthorPeriodRate,Complex.mul_re])

/-- Exactly the original diagonal phase direction, with the literal
period-one normalization in the actual complex w coordinates. -/
theorem bookAuthorSphereRestrictedJet_kernel_iff_period_vertical (w : BookAuthorIntervalLevel)
    (v : BookAuthorDiagonalKernel w.val) :
    bookAuthorSphereRestrictedJet w v = 0 ↔ ∃ a : ℝ, v.val = a • bookAuthorPeriodVertical w.val := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, w.val ∈ bookProjectionWindow i := by
    rcases bookProjectionWindow_cover w.val (bookOriginalLevel_nonzero w) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let L := bookProjectionInverseChartJet i (bookProjectionRatio i w.val)
  let R := bookProjectionRatioJet i w.val
  have he : (bookAuthorSphereRestrictedJet w v : ℂ) = L (R v.val) :=
    congrArg (fun A : C2 →L[ℝ] ℂ => A v.val) (bookProjectionAmbientJet_in_window i w.val hi)
  have hin := (bookProjectionInverseChartJet_bijective i (bookProjectionRatio i w.val)).1
  change ((bookAuthorSphereRestrictedJet w v : ℂ) = 0) ↔ _
  rw [he]
  constructor
  · intro hz
    have hR : R v.val = 0 := hin (hz.trans (map_zero L).symm)
    obtain ⟨c,hc⟩ := (bookProjectionRatioJet_zero_iff_complex_radial i w.val v.val hi).mp hR
    have hmem : c • w.val ∈ BookAuthorDiagonalKernel w.val := hc ▸ v.property
    have hre := (bookAuthorComplexRadial_in_real_kernel w c).mp hmem
    let a := c.im / (2*Real.pi)
    have hE : c = (a : ℂ)*bookAuthorPeriodRate := by
      apply Complex.ext
      · simp [bookAuthorPeriodRate,Complex.mul_re,Complex.mul_im,hre]
      · simp only [bookAuthorPeriodRate,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero,add_zero]
        exact (div_mul_cancel₀ c.im Real.two_pi_pos.ne').symm
    refine ⟨a,hc.trans ?_⟩
    funext j
    change c*w.val j = (a : ℂ)*(bookAuthorPeriodRate*w.val j)
    rw [hE,mul_assoc]
  · rintro ⟨a,ha⟩
    have hR : R v.val = 0 := (bookProjectionRatioJet_zero_iff_complex_radial i w.val v.val hi).mpr
      ⟨(a : ℂ)*bookAuthorPeriodRate,ha.trans (by
        funext j
        change (a : ℂ)*(bookAuthorPeriodRate*w.val j) = (a : ℂ)*bookAuthorPeriodRate*w.val j
        rw [mul_assoc])⟩
    exact (congrArg L hR).trans (map_zero L)

theorem bookAuthorRealKernel_area_radical_iff_period_vertical (w : BookAuthorIntervalLevel)
    (v : BookAuthorDiagonalKernel w.val) :
    (∀ u : BookAuthorDiagonalKernel w.val, bookAuthorAmbientArea v.val u.val = 0) ↔
      ∃ a : ℝ, v.val = a • bookAuthorPeriodVertical w.val := by
  rw [← bookAuthorSphereRestrictedJet_kernel_iff_period_vertical w v]
  let p := bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)
  constructor
  · intro h
    apply bookSphereNativeAuthorArea_nondegenerate p (bookAuthorSphereRestrictedJet w v)
    intro b
    obtain ⟨u,rfl⟩ := bookAuthorSphereRestrictedJet_surjective w b
    exact (bookAuthorSphereRestrictedJet_pullback w v u).trans (h u)
  · intro h u
    rw [← bookAuthorSphereRestrictedJet_pullback w v u]
    have hu : (bookAuthorSphereRestrictedJet w v : ℂ) = (0 : ℂ) := h
    let A := bookSphereNativeAuthorArea p
    have hPair := congrArg (fun t : ℂ => A ![t,bookAuthorSphereRestrictedJet w u]) hu
    exact hPair.trans (A.toAlternatingMap.map_coord_zero (i := 0) rfl)

#print axioms bookProjectionRatioJet_radial_zero
#print axioms bookProjectionRatioJet_surjective_on_real_kernel
#print axioms bookAuthorSphereRestrictedJet_surjective
#print axioms bookProjectionRatioJet_zero_iff_complex_radial
#print axioms bookAuthorComplexRadial_in_real_kernel
#print axioms bookAuthorPeriodVertical_in_real_kernel
#print axioms bookAuthorSphereRestrictedJet_kernel_iff_period_vertical
#print axioms bookAuthorRealKernel_area_radical_iff_period_vertical
end CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank

