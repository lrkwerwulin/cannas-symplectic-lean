import CannasHarness.Chapter28ActualOriginalRawFreePairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.RawActualOriginalRawFreePairing
open CannasHarness.Chapter28ActualRawCenterCoframeLinear

abbrev Z := ((ℝ × ℝ) × (Fin 0→ℂ))
def crossedTriple (u v:Z) : ℝ := 3*(u.1.1*v.1.2-u.1.2*v.1.1)

def literalScaledSymplecticCenter : LinearMap.BilinForm ℝ Z :=
  LinearMap.mk₂ ℝ crossedTriple
    (by
      intro u v w
      change 3*((u.1.1+v.1.1)*w.1.2-(u.1.2+v.1.2)*w.1.1)=_
      unfold crossedTriple; ring)
    (by
      intro a u v
      change 3*((a*u.1.1)*v.1.2-(a*u.1.2)*v.1.1)=a*crossedTriple u v
      unfold crossedTriple; ring)
    (by
      intro u v w
      change 3*(u.1.1*(v.1.2+w.1.2)-u.1.2*(v.1.1+w.1.1))=_
      unfold crossedTriple; ring)
    (by
      intro a u v
      change 3*(u.1.1*(a*v.1.2)-u.1.2*(a*v.1.1))=a*crossedTriple u v
      unfold crossedTriple; ring)

theorem literalScaledSymplecticCenter_alt : literalScaledSymplecticCenter.IsAlt := by
  intro u
  change 3*(u.1.1*u.1.2-u.1.2*u.1.1)=0
  ring

theorem literalScaledSymplecticCenter_nd : literalScaledSymplecticCenter.Nondegenerate := by
  have h (u:Z) (hu:∀v:Z,literalScaledSymplecticCenter u v=0) : u=0 := by
    have h₁ := hu ((0,1),0)
    have h₂ := hu ((1,0),0)
    change 3*(u.1.1*1-u.1.2*0)=0 at h₁
    change 3*(u.1.1*0-u.1.2*1)=0 at h₂
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i↦Fin.elim0 i)
    · change u.1.1=0; linarith only [h₁]
    · change u.1.2=0; linarith only [h₂]
  exact ⟨h,fun u hu↦h u (fun v↦neg_eq_zero.mp
    ((literalScaledSymplecticCenter_alt.neg_eq u v).trans (hu v)))⟩

/-- An actual coframe from the triple-scaled original pairing reads
3y, not y. This distinguishes it from an arbitrary dimension-based
equivalence even in the lowest free block. -/
theorem literal_triple_pairing_has_literal_coframe :
    ∃ P:ℝ≃L[ℝ](Unit→ℝ),∀y:ℝ,P y ()=3*y := by
  let b := Basis.singleton Unit ℝ
  have hA (u v:ℝ) : literalScaledSymplecticCenter
      (actualRawAngleIn (Y:=ℝ) (I:=Fin 0) u) (actualRawAngleIn v)=0 := by
    change 3*(u*0-0*v)=0
    ring
  have hDim : finrank ℝ ℝ=Fintype.card Unit := by simp
  obtain ⟨P,hP⟩ := exists_actualRawCenterFreeCoframe b literalScaledSymplecticCenter
    literalScaledSymplecticCenter_alt literalScaledSymplecticCenter_nd hA
    (fun i _ _↦Fin.elim0 i) hDim
  refine ⟨P,fun y↦?_⟩
  have h := hP y ()
  change P y ()=3*(b ()*y-0*0) at h
  exact h.trans (by simp [b,Basis.singleton_apply])

#print axioms literal_triple_pairing_has_literal_coframe
end CannasHarness.RawActualOriginalRawFreePairing
