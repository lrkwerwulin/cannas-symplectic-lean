import CannasHarness.Chapter30ActualRestrictedPhaseLevelOrbitData

/-! Two genuine quotient maps from the same topological source
with exactly the same fibers give a homeomorphism, with both
projection formulas verified. No compactness, separation, or
assumed topology on the resulting model is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient

theorem actual_same_fiber_quotient_homeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X→Y) (g : X→Z) (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hSame : ∀ x y,f x=f y ↔ g x=g y) :
    ∃ e : Y≃ₜZ,(∀ x,e (f x)=g x) ∧ ∀ x,e.symm (g x)=f x := by
  let F : C(X,Y) := ⟨f,hf.continuous⟩
  let G : C(X,Z) := ⟨g,hg.continuous⟩
  have hF : IsQuotientMap F := hf
  have hG : IsQuotientMap G := hg
  have hp : Function.FactorsThrough G F := fun {x y} h=>(hSame x y).mp h
  have hq : Function.FactorsThrough F G := fun {x y} h=>(hSame x y).mpr h
  let P := hF.lift G hp
  let Q := hG.lift F hq
  have hP (x : X) : P (f x)=g x := DFunLike.congr_fun (hF.lift_comp G hp) x
  have hQ (x : X) : Q (g x)=f x := DFunLike.congr_fun (hG.lift_comp F hq) x
  have hL : LeftInverse Q P := by
    intro y
    obtain ⟨x,rfl⟩ := hf.surjective y
    exact (congrArg Q (hP x)).trans (hQ x)
  have hR : RightInverse Q P := by
    intro z
    obtain ⟨x,rfl⟩ := hg.surjective z
    exact (congrArg P (hQ x)).trans (hP x)
  let e : Y≃ₜZ :=
    { toFun := P
      invFun := Q
      left_inv := hL
      right_inv := hR
      continuous_toFun := P.continuous
      continuous_invFun := Q.continuous }
  exact ⟨e,hP,hQ⟩

#print axioms actual_same_fiber_quotient_homeomorph
end CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
