import CannasHarness.Chapter12ActualPolarMetricEqualityCriterion
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual original standard real symplectic plane with the
entire symmetric positive metric matrix family, including the
off-diagonal entry. No polar answer is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy

abbrev Plane := ℝ × ℝ

def planeX : BookCov Plane := ContinuousLinearMap.fst ℝ ℝ ℝ
def planeY : BookCov Plane := ContinuousLinearMap.snd ℝ ℝ ℝ

def actualBookPlanePotential : Plane →L[ℝ] BookCov Plane :=
  ContinuousLinearMap.smulRightL ℝ Plane (BookCov Plane) planeX planeY

def actualBookPlaneOmega : BookBilin Plane :=
  actualBookPlanePotential -
    ContinuousLinearMap.smulRightL ℝ Plane (BookCov Plane) planeY planeX

theorem actual_book_plane_omega_value (u v : Plane) :
    actualBookPlaneOmega u v=u.1*v.2-u.2*v.1 := rfl

theorem actual_book_plane_omega_is_true_exterior (x u v : Plane) :
    fderiv ℝ (actualBookPlanePotential : Plane → BookCov Plane) x u v -
      fderiv ℝ (actualBookPlanePotential : Plane → BookCov Plane) x v u =
        actualBookPlaneOmega u v := by
  rw [(actualBookPlanePotential.hasFDerivAt (x:=x)).fderiv,actual_book_plane_omega_value]
  change u.1*v.2-v.1*u.2=u.1*v.2-u.2*v.1
  ring

theorem actual_book_plane_omega_alt_skew (u v : Plane) :
    actualBookPlaneOmega u u=0 ∧ actualBookPlaneOmega u v= -actualBookPlaneOmega v u := by
  constructor
  · rw [actual_book_plane_omega_value]
    ring
  · rw [actual_book_plane_omega_value,actual_book_plane_omega_value]
    ring

theorem actual_book_plane_omega_has_zero_left_radical (u : Plane) :
    (∀ v : Plane, actualBookPlaneOmega u v=0) ↔ u=0 := by
  constructor
  · intro h
    have h1 := h (0,1)
    have h2 := h (1,0)
    rw [actual_book_plane_omega_value] at h1 h2
    norm_num at h1 h2
    exact Prod.ext h1 h2
  · intro h v
    simp [h]

def actualBookPlaneMatrix (p q r s : ℝ) : BookEnd Plane :=
  (p • planeX + q • planeY).prod (r • planeX + s • planeY)

theorem actual_book_plane_matrix_value (p q r s : ℝ) (u : Plane) :
    actualBookPlaneMatrix p q r s u=(p*u.1+q*u.2,r*u.1+s*u.2) := rfl

def actualBookPlaneJ₀ : BookEnd Plane := actualBookPlaneMatrix 0 (-1) 1 0

theorem actual_book_plane_J₀_names (u : Plane) : actualBookPlaneJ₀ u=(-u.2,u.1) := by
  simp [actualBookPlaneJ₀,actual_book_plane_matrix_value]

def actualBookPlaneMetric (p q c : ℝ) : BookBilin Plane :=
  let L := ContinuousLinearMap.smulRightL ℝ Plane (BookCov Plane)
  p • L planeX planeX + q • L planeY planeY +
    c • (L planeX planeY + L planeY planeX)

theorem actual_book_plane_metric_value (p q c : ℝ) (u v : Plane) :
    actualBookPlaneMetric p q c u v=p*(u.1*v.1)+q*(u.2*v.2)+
      c*(u.1*v.2+u.2*v.1) := rfl

theorem actual_book_plane_standard_compatibility (u v : Plane) :
    actualBookPlaneOmega u v=actualBookPlaneMetric 1 1 0 (actualBookPlaneJ₀ u) v := by
  simp [actual_book_plane_omega_value,actual_book_plane_metric_value,actual_book_plane_J₀_names]
  ring

def actualBookPlaneDet (p q c : ℝ) : ℝ := p*q-c^2

theorem actual_book_plane_metric_complete_square (p q c : ℝ) (hp : p≠0) (u : Plane) :
    actualBookPlaneMetric p q c u u =
      p*(u.1+(c/p)*u.2)^2+(actualBookPlaneDet p q c/p)*u.2^2 := by
  rw [actual_book_plane_metric_value]
  unfold actualBookPlaneDet
  field_simp [hp]
  ring

theorem actual_book_plane_metric_positive_iff (p q c : ℝ) :
    BookPositiveMetric (actualBookPlaneMetric p q c) ↔ 0<p ∧ 0<actualBookPlaneDet p q c := by
  constructor
  · intro h
    have hp : 0<p := by
      have hP := h.2 ((1:ℝ),0) (by simp)
      simpa [actual_book_plane_metric_value] using hP
    have hh := h.2 (-c/p,1) (by simp)
    rw [actual_book_plane_metric_complete_square p q c hp.ne'] at hh
    have hc : -c/p+c/p=0 := by rw [neg_div,neg_add_cancel]
    change 0 < p*(-c/p+(c/p)*1)^2+(actualBookPlaneDet p q c/p)*1^2 at hh
    rw [mul_one,hc,zero_pow two_ne_zero,mul_zero,one_pow,mul_one,zero_add] at hh
    exact ⟨hp,(div_pos_iff_of_pos_right hp).1 hh⟩
  · rintro ⟨hp,hD⟩
    refine ⟨?_,?_⟩
    · intro u v
      simp only [actual_book_plane_metric_value]
      ring
    · intro u hu
      rw [actual_book_plane_metric_complete_square p q c hp.ne']
      have hcoef := div_pos hD hp
      have hnonneg : 0 ≤ p*(u.1+(c/p)*u.2)^2 :=
        mul_nonneg hp.le (sq_nonneg _)
      by_cases h2 : u.2=0
      · have h1 : u.1≠0 := by
          intro h1
          exact hu (Prod.ext h1 h2)
        have hh : 0 < p*u.1^2 := mul_pos hp (sq_pos_of_ne_zero h1)
        simpa [h2] using hh
      · exact add_pos_of_nonneg_of_pos hnonneg (mul_pos hcoef (sq_pos_of_ne_zero h2))

def actualBookPlaneGenerator (p q c : ℝ) : BookEnd Plane :=
  (actualBookPlaneDet p q c)⁻¹ • actualBookPlaneMatrix (-c) (-q) p c

theorem actual_book_plane_generator_value (p q c : ℝ) (u : Plane) :
    actualBookPlaneGenerator p q c u =
      ((actualBookPlaneDet p q c)⁻¹*(-c*u.1+(-q)*u.2),
        (actualBookPlaneDet p q c)⁻¹*(p*u.1+c*u.2)) := rfl

theorem actual_book_plane_generator_realizes_omega (p q c : ℝ)
    (hd : actualBookPlaneDet p q c≠0) (u v : Plane) :
    actualBookPlaneOmega u v=actualBookPlaneMetric p q c (actualBookPlaneGenerator p q c u) v := by
  rw [actual_book_plane_omega_value,actual_book_plane_metric_value,actual_book_plane_generator_value]
  change _ = p*((actualBookPlaneDet p q c)⁻¹*(-c*u.1+(-q)*u.2)*v.1) +
    q*((actualBookPlaneDet p q c)⁻¹*(p*u.1+c*u.2)*v.2) +
      c*((actualBookPlaneDet p q c)⁻¹*(-c*u.1+(-q)*u.2)*v.2+
        (actualBookPlaneDet p q c)⁻¹*(p*u.1+c*u.2)*v.1)
  field_simp [hd]
  unfold actualBookPlaneDet
  ring

theorem actual_book_plane_generator_skew (p q c : ℝ)
    (hp : 0<p) (hd : 0<actualBookPlaneDet p q c) (u v : Plane) :
    actualBookPlaneMetric p q c (actualBookPlaneGenerator p q c u) v =
      -actualBookPlaneMetric p q c u (actualBookPlaneGenerator p q c v) := by
  have hG := (actual_book_plane_metric_positive_iff p q c).2 ⟨hp,hd⟩
  rw [←actual_book_plane_generator_realizes_omega p q c hd.ne',
    hG.1 u,←actual_book_plane_generator_realizes_omega p q c hd.ne']
  exact (actual_book_plane_omega_alt_skew u v).2

theorem actual_book_plane_generator_square (p q c : ℝ)
    (hd : actualBookPlaneDet p q c≠0) :
    actualBookPlaneGenerator p q c * actualBookPlaneGenerator p q c =
      -((actualBookPlaneDet p q c)⁻¹ • (1:BookEnd Plane)) := by
  let d := actualBookPlaneDet p q c
  apply ContinuousLinearMap.ext
  intro u
  change actualBookPlaneGenerator p q c (actualBookPlaneGenerator p q c u)= -(d⁻¹ • u)
  rw [actual_book_plane_generator_value,actual_book_plane_generator_value]
  apply Prod.ext
  · change d⁻¹*(-c*(d⁻¹*(-c*u.1+(-q)*u.2))+(-q)*(d⁻¹*(p*u.1+c*u.2))) =
      -(d⁻¹*u.1)
    have hD : d≠0 := hd
    field_simp [hD]
    dsimp [d,actualBookPlaneDet]
    ring
  · change d⁻¹*(p*(d⁻¹*(-c*u.1+(-q)*u.2))+c*(d⁻¹*(p*u.1+c*u.2))) =
      -(d⁻¹*u.2)
    have hD : d≠0 := hd
    field_simp [hD]
    dsimp [d,actualBookPlaneDet]
    ring

#print axioms actual_book_plane_omega_is_true_exterior
#print axioms actual_book_plane_omega_has_zero_left_radical
#print axioms actual_book_plane_standard_compatibility
#print axioms actual_book_plane_metric_positive_iff
#print axioms actual_book_plane_generator_realizes_omega
#print axioms actual_book_plane_generator_skew
#print axioms actual_book_plane_generator_square
end CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy
