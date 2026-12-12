import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.Normed.Module.Basic

/-! Use the actual algebraic quotient by the kernel of the
given genuine continuous-linear representation. This remembers
the exact original kernel and does not posit effectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Function Topology
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev ActualEffectiveLinearGroup (ρ : H→*(E≃L[ℝ]E)) :=
  H ⧸ ρ.ker

def actualEffectiveLinearRep (ρ : H→*(E≃L[ℝ]E)) :
    ActualEffectiveLinearGroup ρ→*(E≃L[ℝ]E) :=
  QuotientGroup.kerLift ρ

theorem actual_effective_linear_rep_mk (ρ : H→*(E≃L[ℝ]E)) (a : H) :
    actualEffectiveLinearRep ρ (QuotientGroup.mk a)=ρ a :=
  QuotientGroup.kerLift_mk ρ a

theorem actual_effective_linear_rep_faithful (ρ : H→*(E≃L[ℝ]E)) :
    Injective (actualEffectiveLinearRep ρ) :=
  QuotientGroup.kerLift_injective ρ

theorem actual_effective_linear_group_finite [Finite H] (ρ : H→*(E≃L[ℝ]E)) :
    Finite (ActualEffectiveLinearGroup ρ) :=
  Finite.of_surjective (QuotientGroup.mk' ρ.ker) QuotientGroup.mk_surjective

@[reducible]
def actualLinearRepAction (ρ : H→*(E≃L[ℝ]E)) : MulAction H E where
  smul a := ρ a
  one_smul x := by
    change (ρ 1) x=x
    rw [map_one]
    rfl
  mul_smul a b x := by
    change (ρ (a*b)) x=(ρ a) ((ρ b) x)
    rw [map_mul]
    rfl

theorem actual_effective_linear_rep_fixed_quotient_iff
    (ρ : H→*(E≃L[ℝ]E)) (x : E) :
    (∀ b : ActualEffectiveLinearGroup ρ,(actualEffectiveLinearRep ρ b) x=x → b=1) ↔
      ∀ a : H,(ρ a) x=x → a∈ρ.ker := by
  constructor
  · intro h a ha
    have hh : (QuotientGroup.mk a : ActualEffectiveLinearGroup ρ)=1 :=
      h (QuotientGroup.mk a) ((congrArg (fun f : E≃L[ℝ]E=>f x) (actual_effective_linear_rep_mk ρ a)).trans ha)
    apply (MonoidHom.mem_ker).mpr
    have e := congrArg (actualEffectiveLinearRep ρ) hh
    rw [actual_effective_linear_rep_mk,map_one] at e
    exact e
  · intro h b hb
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective b
    have ha : (ρ a) x=x :=
      (congrArg (fun f : E≃L[ℝ]E=>f x) (actual_effective_linear_rep_mk ρ a)).symm.trans hb
    apply actual_effective_linear_rep_faithful ρ
    rw [actual_effective_linear_rep_mk,map_one]
    exact (MonoidHom.mem_ker).mp (h a ha)

#print axioms actual_effective_linear_rep_faithful
#print axioms actual_effective_linear_group_finite
#print axioms actual_effective_linear_rep_fixed_quotient_iff
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
