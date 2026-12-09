import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalGradeCohomology
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Graded deformation retractions and genuine degreewise cycle/boundary
quotients, including their algebraic scalar extension. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open scoped TensorProduct
open TensorProduct

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Retract

variable {R V J : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup J] [Module R J]

/-- A genuine graded chain deformation retraction; not a statement about
what cohomology should be. -/
structure NativeGradeRetract (g : ℤ → Submodule R V) (h : ℤ → Submodule R J)
    (d : V →ₗ[R] V) (c : J →ₗ[R] J) where
  inc : V →ₗ[R] J
  ret : J →ₗ[R] V
  hom : J →ₗ[R] J
  inc_chain : ∀ x, c (inc x) = inc (d x)
  ret_chain : ∀ x, d (ret x) = ret (c x)
  ret_inc : ∀ x, ret (inc x) = x
  hom_eq : ∀ x, c (hom x) + hom (c x) = x - inc (ret x)
  inc_grade : ∀ i x, x ∈ g i → inc x ∈ h i
  ret_grade : ∀ i x, x ∈ h i → ret x ∈ g i
  hom_grade : ∀ i x, x ∈ h i → hom x ∈ h (i-1)

variable {g : ℤ → Submodule R V} {h : ℤ → Submodule R J}
    {d : V →ₗ[R] V} {c : J →ₗ[R] J} (L : NativeGradeRetract g h d c)

/-- Explicit cohomological equivalence induced by the genuine inclusion,
with inverse induced by the genuine retraction. -/
def NativeGradeRetract.cohomEquiv (hd : ∀ x, d (d x)=0) (hc : ∀ x, c (c x)=0)
    (gd : DDegree g d) (gc : DDegree h c) (j : ℤ) :
    actualDegreeH g d hd gd j ≃ₗ[R] actualDegreeH h c hc gc j := by
  let I := mapActualDegreeH g h d c hd hc gd gc L.inc L.inc_chain L.inc_grade j
  let P := mapActualDegreeH h g c d hc hd gc gd L.ret L.ret_chain L.ret_grade j
  refine { I with invFun := P, left_inv := ?_, right_inv := ?_ }
  · intro q
    refine Submodule.Quotient.induction_on _ q (fun x => ?_)
    change P (I (Submodule.Quotient.mk x)) = _
    dsimp only [P,I]
    rw [mapActualDegreeH_mk,mapActualDegreeH_mk]
    congr 1
    exact Subtype.ext (L.ret_inc x.val)
  · intro q
    refine Submodule.Quotient.induction_on _ q (fun x => ?_)
    change I (P (Submodule.Quotient.mk x)) = _
    dsimp only [P,I]
    rw [mapActualDegreeH_mk,mapActualDegreeH_mk]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨⟨-L.hom x, Submodule.neg_mem _ (L.hom_grade j x x.property.1)⟩, ?_⟩
    apply Subtype.ext
    have hx : c x = 0 := x.property.2
    have he := L.hom_eq x.val
    rw [hx,map_zero,add_zero] at he
    change c (-L.hom x) = L.inc (L.ret x) - (x : J)
    rw [map_neg,he,neg_sub]

theorem NativeGradeRetract.cohomEquiv_mk (hd : ∀ x, d (d x)=0) (hc : ∀ x, c (c x)=0)
    (gd : DDegree g d) (gc : DDegree h c) (j : ℤ) (x : degreeCycles g d j) :
    L.cohomEquiv hd hc gd gc j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapDegreeCycles g h d c L.inc L.inc_chain L.inc_grade j x) := rfl

end Retract

section Scalar

variable {R S V J : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [AddCommGroup J] [Module R J]

theorem baseChange_maps_submodule (f : V →ₗ[R] J) (u : Submodule R V) (v : Submodule R J)
    (hf : ∀ x, x ∈ u → f x ∈ v)
    (x : S ⊗[R] V) (hx : x ∈ u.baseChange S) : f.baseChange S x ∈ v.baseChange S := by
  obtain ⟨p,rfl⟩ := hx
  induction p using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    exact Submodule.zero_mem _
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem s (hf x x.property)
  | add p q hp hq =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hp hq

theorem baseChange_DDgree (g : ℤ → Submodule R V) (d : V →ₗ[R] V) (hd : DDegree g d) :
    DDegree (fun i => (g i).baseChange S) (d.baseChange S) :=
  fun i x hx => baseChange_maps_submodule d (g i) (g (i+1)) (hd i) x hx

theorem baseChange_square_zero (d : V →ₗ[R] V) (hd : ∀ x, d (d x) = 0) (p : S ⊗[R] V) :
    d.baseChange S (d.baseChange S p) = 0 := by
  have he : d.comp d = 0 := LinearMap.ext hd
  have H : (d.baseChange S).comp (d.baseChange S) = 0 := by
    rw [← LinearMap.baseChange_comp,he,LinearMap.baseChange_zero]
  exact LinearMap.congr_fun H p

variable {g : ℤ → Submodule R V} {h : ℤ → Submodule R J}
    {d : V →ₗ[R] V} {c : J →ₗ[R] J}

/-- Scalar extension of the actual chain maps and chain homotopy.
No flatness theorem or independently supplied cohomology is used. -/
def NativeGradeRetract.baseChange (L : NativeGradeRetract g h d c) :
    NativeGradeRetract (fun i => (g i).baseChange S) (fun i => (h i).baseChange S)
      (d.baseChange S) (c.baseChange S) where
  inc := L.inc.baseChange S
  ret := L.ret.baseChange S
  hom := L.hom.baseChange S
  inc_chain := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp only [LinearMap.baseChange_tmul, L.inc_chain]
    | add p q hp hq => simp [hp,hq]
  ret_chain := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp only [LinearMap.baseChange_tmul, L.ret_chain]
    | add p q hp hq => simp [hp,hq]
  ret_inc := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp only [LinearMap.baseChange_tmul, L.ret_inc]
    | add p q hp hq => simp [hp,hq]
  hom_eq := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp only [LinearMap.baseChange_tmul, ← tmul_add, L.hom_eq, tmul_sub]
    | add p q hp hq =>
      simp only [map_add]
      rw [add_add_add_comm, hp, hq]
      abel
  inc_grade := fun j x hx => baseChange_maps_submodule L.inc (g j) (h j) (L.inc_grade j) x hx
  ret_grade := fun j x hx => baseChange_maps_submodule L.ret (h j) (g j) (L.ret_grade j) x hx
  hom_grade := fun j x hx => baseChange_maps_submodule L.hom (h j) (h (j-1)) (L.hom_grade j) x hx

end Scalar

end CannasHarness.Smooth.Ch30CartanPrincipal
