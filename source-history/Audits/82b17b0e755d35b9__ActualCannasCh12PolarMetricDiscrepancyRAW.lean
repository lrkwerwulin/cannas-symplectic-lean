import CannasHarness.Chapter12ActualPlanePolarMetricWitness
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy.Literal
open Ch12BookPolarMetricDiscrepancy
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_original_polar_metric_equality_criterion {G B : BookBilin E}
    (hG : BookPositiveMetric G) (P : ActualBookPolarData G B) :
    ((∀ x y : E, B x (P.complex y)=G x y) ↔ P.positiveFactor=1) ∧
    ((∀ x y : E, B x (P.complex y)=G x y) ↔
      P.generator*P.generator=(-1:BookEnd E)) :=
  ⟨book_polar_induced_initial_iff_factor_identity hG P,
    book_polar_induced_initial_iff_generator_is_complex hG P⟩

theorem raw_plane_polar_actual_positive_factor_and_induced {p q c : ℝ}
    (hp : 0<p) (hd : 0<p*q-c^2) :
    ∃ D : ActualBookPolarData (actualBookPlaneMetric p q c) actualBookPlaneOmega,
      D.positiveFactor=(Real.sqrt (p*q-c^2))⁻¹ • (1:BookEnd Plane) ∧
      ∀ x y : Plane, actualBookPlaneOmega x (D.complex y)=
        actualBookPlaneMetric p q c x y / Real.sqrt (p*q-c^2) :=
  ⟨actualBookPlanePolarData p q c hp hd,rfl,actual_book_plane_induced_metric_exact hp hd⟩

theorem raw_original_plane_metric_determinant_one {p q c : ℝ}
    (hp : 0<p) (hd : 0<p*q-c^2) :
    (∀ x y : Plane, actualBookPlaneOmega x (actualBookPlaneJ p q c y)=
      actualBookPlaneMetric p q c x y) ↔ p*q-c^2=1 :=
  actual_book_plane_induced_initial_iff_determinant_one hp hd

theorem raw_original_printed_inequality_actual_witness :
    actualBookPlaneOmega (1,0) (actualBookPlaneJ 2 2 0 (1,0))=1 ∧
      actualBookPlaneMetric 2 2 0 (1,0) (1,0)=2 :=
  actual_book_plane_twice_standard_witness.2.2

#print axioms raw_original_polar_metric_equality_criterion
#print axioms raw_plane_polar_actual_positive_factor_and_induced
#print axioms raw_original_plane_metric_determinant_one
#print axioms raw_original_printed_inequality_actual_witness
end CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy.Literal
