import CannasHarness.Chapter17ActualKodairaThurstonActualFundamentalLoopGroup
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

noncomputable section
open Function Topology
open scoped unitInterval commutatorElement
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasCoverLoopRAW

theorem raw_literal_square_not_just_label (q : ActualKTQuotient) (p r : Path q q) :
    ktActualLoopClass p = ktActualLoopClass r ↔
      ∃ H : I×I → ActualKTQuotient, Continuous H ∧
        (∀ t, H (0,t) = p t) ∧ (∀ t, H (1,t) = r t) ∧
        (∀ s, H (s,0) = q) ∧ (∀ s, H (s,1) = q) :=
  ktActualLoopClass_eq_iff p r

theorem raw_native_quotient_operations (q : ActualKTQuotient) (p r : Path q q) :
    ktActualLoopClass (p.trans r) = ktActualLoopClass p * ktActualLoopClass r ∧
    ktActualLoopClass p.symm = (ktActualLoopClass p)⁻¹ ∧
    ktActualLoopClass (Path.refl q) = 1 :=
  ⟨ktActualLoopClass_trans p r,ktActualLoopClass_symm p,ktActualLoopClass_refl q⟩

/-- One actual x₂ readout of the two traversal orders distinguishes their
fixed-endpoint homotopy classes. The base lift is the real origin. -/
theorem raw_actual_path_order_has_distinct_x2 (q : ActualKTQuotient) (hx : ktProjection (0 : Phase) = q) :
    ∃ p r : Path q q,
      ktBasedLift (0 : Phase) hx (p.trans r) 1 (1 : Fin 4) = 1 ∧
      ktBasedLift (0 : Phase) hx (r.trans p) 1 (1 : Fin 4) = 0 ∧
      ¬ KTFixedEndpointHomotopy (p.trans r) (r.trans p) q q := by
  obtain ⟨p,hp⟩ := ktBasedLoopLabel_surjective (0 : Phase) hx (printedLetter (3 : Fin 4))
  obtain ⟨r,hr⟩ := ktBasedLoopLabel_surjective (0 : Phase) hx (printedLetter (1 : Fin 4))
  have hp₁ := ktBasedLoopLabel_trans (0 : Phase) hx p r
  have hp₂ := ktBasedLoopLabel_trans (0 : Phase) hx r p
  rw [hp,hr] at hp₁
  rw [hp,hr] at hp₂
  have hv₁ : ktBasedLift (0 : Phase) hx (p.trans r) 1 (1 : Fin 4) = 1 := by
    rw [(ktBasedLoopLabel_eq_iff _ hx _ _).1 hp₁,mul_smul]
    change printedGenerator (3 : Fin 4) (printedGenerator (1 : Fin 4) (0 : Phase)) 1 = 1
    rw [printedGenerator_literal (3 : Fin 4),printedGenerator_literal (1 : Fin 4)]
    change (0 : ℝ) + (0 + 1) = 1
    norm_num
  have hv₂ : ktBasedLift (0 : Phase) hx (r.trans p) 1 (1 : Fin 4) = 0 := by
    rw [(ktBasedLoopLabel_eq_iff _ hx _ _).1 hp₂,mul_smul]
    change printedGenerator (1 : Fin 4) (printedGenerator (3 : Fin 4) (0 : Phase)) 1 = 0
    rw [printedGenerator_literal (1 : Fin 4),printedGenerator_literal (3 : Fin 4)]
    change (0 : ℝ) + 0 = 0
    norm_num
  refine ⟨p,r,hv₁,hv₂,?_⟩
  intro H
  have h := (ktBasedHomotopy_iff_label (0 : Phase) hx _ _).1 H
  have he : ktBasedLift (0 : Phase) hx (p.trans r) 1 = ktBasedLift (0 : Phase) hx (r.trans p) 1 := by
    rw [← ktBasedLoopLabel_smul,← ktBasedLoopLabel_smul,h]
  have hcontra := congrFun he (1 : Fin 4)
  rw [hv₁,hv₂] at hcontra
  exact one_ne_zero hcontra

/-- The original positive shear relation survives in the actual quotient of
based loops. The witnesses arise by projecting real affine arcs. -/
theorem raw_actual_loop_commutator {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    ∃ p r s : Path q q,
      ktBasedLoopLabel x hx p = printedLetter (3 : Fin 4) ∧
      ktBasedLoopLabel x hx r = printedLetter (1 : Fin 4) ∧
      ktBasedLoopLabel x hx s = printedLetter (0 : Fin 4) ∧
      ⁅ktActualLoopClass p,ktActualLoopClass r⁆ = ktActualLoopClass s := by
  obtain ⟨p,hp⟩ := ktBasedLoopLabel_surjective x hx (printedLetter (3 : Fin 4))
  obtain ⟨r,hr⟩ := ktBasedLoopLabel_surjective x hx (printedLetter (1 : Fin 4))
  obtain ⟨s,hs⟩ := ktBasedLoopLabel_surjective x hx (printedLetter (0 : Fin 4))
  refine ⟨p,r,s,hp,hr,hs,?_⟩
  let E := ktActualFundamentalLoopGroupEquiv x hx
  apply E.injective
  rw [map_commutatorElement]
  change ⁅ktBasedLoopLabel x hx p,ktBasedLoopLabel x hx r⁆ = ktBasedLoopLabel x hx s
  rw [hp,hr,hs,printed_commutator_positive]

theorem raw_loop_label_kernel_is_genuine_null_square {q : ActualKTQuotient}
    (x : Phase) (hx : ktProjection x = q) (p : Path q q) :
    ktActualFundamentalLoopGroupEquiv x hx (ktActualLoopClass p) = 1 ↔
      ∃ H : I×I → ActualKTQuotient, Continuous H ∧
        (∀ t, H (0,t) = p t) ∧ (∀ t, H (1,t) = q) ∧
        (∀ s, H (s,0) = q) ∧ (∀ s, H (s,1) = q) :=
  ktBasedLoopLabel_eq_one_iff_null x hx p

#print axioms raw_literal_square_not_just_label
#print axioms raw_native_quotient_operations
#print axioms raw_actual_path_order_has_distinct_x2
#print axioms raw_actual_loop_commutator
#print axioms raw_loop_label_kernel_is_genuine_null_square

end CannasCoverLoopRAW
