import CannasHarness.Chapter28SaturatedIntegralPeriodSplit
import Mathlib.Data.Real.Basic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function LinearMap Module
namespace CannasHarness.Chapter28ActualIntegralPeriodBasisExtension
open CannasHarness.Chapter28SaturatedIntegralPeriodSplit

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]
  (N : Submodule R E) (s : (E⧸N)→ₗ[R]E) (hs : N.mkQ.comp s=LinearMap.id)

/-- Explicit subtraction of the exact quotient representative
chosen by the actual integer splitting. -/
def periodKernelProjection : E→ₗ[R]N :=
  (LinearMap.id-s.comp N.mkQ).codRestrict N (fun x↦by
    apply (Submodule.Quotient.mk_eq_zero (p:=N)).mp
    change N.mkQ (x-s (N.mkQ x))=0
    have h := LinearMap.congr_fun hs (N.mkQ x)
    change N.mkQ (s (N.mkQ x))=N.mkQ x at h
    rw [map_sub,h,sub_self])

/-- Actual product decomposition on the ambient integer lattice,
fixing the designated embedded sublattice component literally. -/
def actualPeriodLatticeDecomposition : (N×(E⧸N))≃ₗ[R]E := by
  let f := N.subtype.coprod s
  let g := (periodKernelProjection N s hs).prod N.mkQ
  refine LinearEquiv.ofLinear f g ?_ ?_
  · apply LinearMap.ext
    intro x
    change (x-s (N.mkQ x))+s (N.mkQ x)=x
    abel
  · apply LinearMap.ext
    intro p
    apply Prod.ext
    · apply Subtype.ext
      have h₀ : N.mkQ p.1=0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ N]
        exact p.1.property
      have h₁ := LinearMap.congr_fun hs p.2
      change N.mkQ (s p.2)=p.2 at h₁
      change (p.1:E)+s p.2-s (N.mkQ ((p.1:E)+s p.2))=(p.1:E)
      rw [map_add,h₀,h₁,zero_add,add_sub_cancel_right]
    · have h₀ : N.mkQ p.1=0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ N]
        exact p.1.property
      have h₁ := LinearMap.congr_fun hs p.2
      change N.mkQ (s p.2)=p.2 at h₁
      change N.mkQ ((p.1:E)+s p.2)=p.2
      rw [map_add,h₀,h₁,zero_add]

theorem actualPeriodLatticeDecomposition_apply (p : N×(E⧸N)) :
    actualPeriodLatticeDecomposition N s hs p=(p.1:E)+s p.2 := rfl

theorem actualPeriodLatticeDecomposition_left (x : N) :
    actualPeriodLatticeDecomposition N s hs (x,0)=(x:E) := by
  rw [actualPeriodLatticeDecomposition_apply]
  change (x:E)+s 0=(x:E)
  rw [map_zero,add_zero]

variable [Module.Finite R E] [IsDomain R] [IsPrincipalIdealRing R]

/-- Extends the prescribed integer basis of a saturated embedded
period sublattice, not merely some other basis obtained from Smith
form. The complementary columns arise from the exact quotient. -/
theorem saturatedPeriod_prescribedBasis_extends {I : Type} (b : Basis I R N)
    (hN : periodSaturated N) :
    ∃ (J : Type) (B : Basis (I⊕J) R E),∀ i : I,B (Sum.inl i)=(b i:E) := by
  letI : Module.IsTorsionFree R (E⧸N) := periodQuotient_torsionFree N hN
  letI : Module.Finite R (E⧸N) := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  letI : Module.Free R (E⧸N) := Module.free_of_finite_type_torsion_free'
  obtain ⟨t,ht⟩ := periodQuotient_exists_split N hN
  let g := Module.Free.chooseBasis R (E⧸N)
  let e := actualPeriodLatticeDecomposition N t ht
  refine ⟨Module.Free.ChooseBasisIndex R (E⧸N),(b.prod g).map e,?_⟩
  intro i
  rw [Basis.map_apply]
  change actualPeriodLatticeDecomposition N t ht ((b.prod g) (Sum.inl i))=(b i:E)
  rw [actualPeriodLatticeDecomposition_apply,
    Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,map_zero,add_zero]

end CannasHarness.Chapter28ActualIntegralPeriodBasisExtension
