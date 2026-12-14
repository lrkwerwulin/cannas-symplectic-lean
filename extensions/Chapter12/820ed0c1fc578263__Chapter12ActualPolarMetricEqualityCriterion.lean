import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Exact equality criterion behind the original Ch12 p.69/p.70
remark on the discrepancy between the initial metric and the
metric induced by its polar compatible complex structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
namespace CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev BookEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev BookCov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev BookBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] BookCov E

def BookPositiveMetric (G : BookBilin E) : Prop :=
  (∀ x y : E, G x y=G y x) ∧ (∀ x : E, x≠0 → 0<G x x)

def BookSqPositive (G : BookBilin E) (P : BookEnd E) : Prop :=
  ∀ x : E, x≠0 → 0<G (P x) x

theorem book_metric_pairing_separates {G : BookBilin E} (hG : BookPositiveMetric G)
    {x y : E} (h : ∀ v : E, G x v=G y v) : x=y := by
  apply sub_eq_zero.mp
  by_contra hn
  have hp := hG.2 (x-y) hn
  have he := h (x-y)
  rw [map_sub G x y,sub_apply,he,sub_self] at hp
  exact (lt_irrefl (0:ℝ)) hp

/-- All conditions are the polar conditions on the same signed operators.
Existence is not assumed by the later actual 2-dimensional construction. -/
structure ActualBookPolarData (G B : BookBilin E) where
  generator : BookEnd E
  positiveFactor : BookEnd E
  complex : BookEnd E
  realizes : ∀ x y : E, B x y=G (generator x) y
  factor : generator=positiveFactor*complex
  commute : positiveFactor*complex=complex*positiveFactor
  generator_skew : ∀ x y : E, G (generator x) y= -G x (generator y)
  root_sq : positiveFactor*positiveFactor= -(generator*generator)
  factor_positive : BookSqPositive G positiveFactor
  factor_selfAdjoint : ∀ x y : E, G (positiveFactor x) y=G x (positiveFactor y)
  complex_sq : complex*complex=(-1:BookEnd E)
  complex_isometry : ∀ x y : E, G (complex x) (complex y)=G x y

theorem book_polar_induced_equals_factor {G B : BookBilin E} (P : ActualBookPolarData G B)
    (x y : E) : B x (P.complex y)=G (P.positiveFactor x) y := by
  have he : P.generator x=P.complex (P.positiveFactor x) :=
    congrArg (fun Q : BookEnd E => Q x) (P.factor.trans P.commute)
  rw [P.realizes,he,P.complex_isometry]

theorem book_positive_operator_plus_scalar_has_zero_kernel {G : BookBilin E}
    (hG : BookPositiveMetric G) {P : BookEnd E} (hP : BookSqPositive G P)
    {a : ℝ} (ha : 0<a) (x : E)
    (hx : (P+a • (1:BookEnd E)) x=0) : x=0 := by
  by_contra hn
  have hp := hP x hn
  have h' : G (P x) x + a*G x x = 0 := by
    have h := congrArg (fun y : E => G y x) hx
    change G (P x+a • x) x=G 0 x at h
    rwa [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,map_zero,zero_apply] at h
  linarith only [add_pos hp (mul_pos ha (hG.2 x hn)),h']

theorem book_positive_square_root_scalar_unique {G : BookBilin E}
    (hG : BookPositiveMetric G) {P : BookEnd E} (hP : BookSqPositive G P) {a : ℝ}
    (ha : 0<a) (hSq : P*P=a^2 • (1:BookEnd E)) : P=a • (1:BookEnd E) := by
  have e : (P+a • (1:BookEnd E))*(P-a • (1:BookEnd E)) = 0 := by
    rw [mul_sub,add_mul,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
      mul_smul_comm,smul_mul_assoc,one_mul,smul_smul,hSq,pow_two]
    abel_nf
  apply ContinuousLinearMap.ext
  intro x
  have h0 := congrArg (fun Q : BookEnd E => Q x) e
  change (P+a • (1:BookEnd E)) ((P-a • (1:BookEnd E)) x)=0 at h0
  have h := book_positive_operator_plus_scalar_has_zero_kernel hG hP ha _ h0
  change P x-a • x=0 at h
  exact sub_eq_zero.mp h

theorem book_polar_induced_initial_iff_factor_identity {G B : BookBilin E}
    (hG : BookPositiveMetric G) (P : ActualBookPolarData G B) :
    (∀ x y : E, B x (P.complex y)=G x y) ↔ P.positiveFactor=1 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    change P.positiveFactor x=x
    apply book_metric_pairing_separates hG
    intro y
    exact (book_polar_induced_equals_factor P x y).symm.trans (h x y)
  · intro h x y
    rw [book_polar_induced_equals_factor P,h]
    rfl

theorem book_polar_factor_identity_iff_generator_is_complex {G B : BookBilin E}
    (hG : BookPositiveMetric G) (P : ActualBookPolarData G B) :
    P.positiveFactor=1 ↔ P.generator*P.generator=(-1:BookEnd E) := by
  constructor
  · intro h
    have he := P.root_sq
    rw [h,one_mul] at he
    simpa only [neg_neg] using congrArg Neg.neg he.symm
  · intro h
    have he : P.positiveFactor*P.positiveFactor=(1:ℝ)^2 • (1:BookEnd E) := by
      rw [P.root_sq,h,neg_neg]
      norm_num
    simpa only [one_smul] using book_positive_square_root_scalar_unique
      hG P.factor_positive (by norm_num : (0:ℝ)<1) he

theorem book_polar_induced_initial_iff_generator_is_complex {G B : BookBilin E}
    (hG : BookPositiveMetric G) (P : ActualBookPolarData G B) :
    (∀ x y : E, B x (P.complex y)=G x y) ↔ P.generator*P.generator=(-1:BookEnd E) :=
  (book_polar_induced_initial_iff_factor_identity hG P).trans
    (book_polar_factor_identity_iff_generator_is_complex hG P)

#print axioms book_metric_pairing_separates
#print axioms book_polar_induced_equals_factor
#print axioms book_positive_square_root_scalar_unique
#print axioms book_polar_induced_initial_iff_factor_identity
#print axioms book_polar_induced_initial_iff_generator_is_complex
end CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy
