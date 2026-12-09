import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalGrading

/-! Degree-by-degree linear cohomology quotients and the exact split
Cartan comparison. No assertion about geometric identification here. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {R A V J : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup J] [Module R J]

abbrev DDegree (g : ℤ → Submodule R V) (d : V →ₗ[R] V) :=
  ∀ j v, v ∈ g j → d v ∈ g (j+1)

def degreeCycles (g : ℤ → Submodule R V) (d : V →ₗ[R] V) (j : ℤ) : Submodule R V :=
  g j ⊓ LinearMap.ker d

def degreeBoundaries (g : ℤ → Submodule R V) (d : V →ₗ[R] V)
    (hd : ∀ v, d (d v) = 0) (hgd : DDegree g d) (j : ℤ) :
    g (j-1) →ₗ[R] degreeCycles g d j :=
  (d.comp (g (j-1)).subtype).codRestrict _
    (fun v => by
      refine ⟨?_,hd v⟩
      simpa using hgd (j-1) v v.property)

abbrev actualDegreeH (g : ℤ → Submodule R V) (d : V →ₗ[R] V)
    (hd : ∀ v, d (d v) = 0) (hgd : DDegree g d) (j : ℤ) :=
  degreeCycles g d j ⧸ LinearMap.range (degreeBoundaries g d hd hgd j)

def mapDegreeCycles (g : ℤ → Submodule R V) (h : ℤ → Submodule R J)
    (d : V →ₗ[R] V) (e : J →ₗ[R] J) (f : V →ₗ[R] J)
    (hf : ∀ a, e (f a) = f (d a)) (hgf : ∀ i a, a ∈ g i → f a ∈ h i) (j : ℤ) :
    degreeCycles g d j →ₗ[R] degreeCycles h e j :=
  (f.comp (degreeCycles g d j).subtype).codRestrict _
    (fun v => by
      refine ⟨hgf j v v.property.1, ?_⟩
      change e (f v) = 0
      have h0 : d v = 0 := v.property.2
      rw [hf,h0,map_zero])

def mapActualDegreeH (g : ℤ → Submodule R V) (h : ℤ → Submodule R J)
    (d : V →ₗ[R] V) (e : J →ₗ[R] J) (hd : ∀ a, d (d a) = 0) (he : ∀ a, e (e a) = 0)
    (hgd : DDegree g d) (hhe : DDegree h e)
    (f : V →ₗ[R] J) (hf : ∀ a, e (f a) = f (d a))
    (hgf : ∀ i a, a ∈ g i → f a ∈ h i) (j : ℤ) :
    actualDegreeH g d hd hgd j →ₗ[R] actualDegreeH h e he hhe j :=
  (LinearMap.range (degreeBoundaries g d hd hgd j)).liftQ
    ((LinearMap.range (degreeBoundaries h e he hhe j)).mkQ.comp
      (mapDegreeCycles g h d e f hf hgf j)) (by
        rintro _ ⟨v,rfl⟩
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        refine ⟨⟨f v,hgf (j-1) v v.property⟩, ?_⟩
        apply Subtype.ext
        exact hf v)

theorem mapActualDegreeH_mk (g : ℤ → Submodule R V) (h : ℤ → Submodule R J)
    (d : V →ₗ[R] V) (e : J →ₗ[R] J) (hd : ∀ a, d (d a) = 0) (he : ∀ a, e (e a) = 0)
    (hgd : DDegree g d) (hhe : DDegree h e)
    (f : V →ₗ[R] J) (hf : ∀ a, e (f a) = f (d a))
    (hgf : ∀ i a, a ∈ g i → f a ∈ h i) (j : ℤ) (v : degreeCycles g d j) :
    mapActualDegreeH g h d e hd he hgd hhe f hf hgf j (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mapDegreeCycles g h d e f hf hgf j v) := rfl

/-- The actual graded cohomology iso for the split Cartan model, induced by
constant inclusion and evaluation at the curvature operator. -/
def splitCartanDegreeHEquiv (g : ℤ → Submodule R A) (d F : A →ₗ[R] A)
    (hd : ∀ a, d (d a) = 0) (hc : ∀ a, d (F a) = F (d a))
    (hgd : DDegree g d) (hgF : ∀ i a, a ∈ g i → F a ∈ g (i+2)) (j : ℤ) :
    actualDegreeH g d hd hgd j ≃ₗ[R]
      actualDegreeH (splitGrade g) (splitD d F) (splitD_squared d F hd hc)
      (fun i _ h => splitD_raises_grade g d F hgd hgF i h) j := by
  let G := splitGrade g
  let D := splitD d F
  let hD := splitD_squared d F hd hc
  let hgD : DDegree G D := fun i _ h => splitD_raises_grade g d F hgd hgF i h
  let hI : ∀ p, D (splitIncl (R := R) p) = splitIncl (R := R) (d p) := splitIncl_chain d F
  let hP : ∀ p, d (splitEval F p) = splitEval F (D p) :=
    fun p => (splitEval_chain d F hc p).symm
  let I := mapActualDegreeH g G d D hd hD hgd hgD splitIncl hI
    (fun i _ h => splitIncl_pres_grade g i h) j
  let P := mapActualDegreeH G g D d hD hd hgD hgd (splitEval F) hP
    (fun i _ h => splitEval_pres_grade g F hgF i h) j
  refine { I with invFun := P, left_inv := ?_, right_inv := ?_ }
  · intro q
    refine Submodule.Quotient.induction_on _ q (fun x => ?_)
    change P (I (Submodule.Quotient.mk x)) = _
    dsimp only [P,I]
    rw [mapActualDegreeH_mk,mapActualDegreeH_mk]
    congr 1
    apply Subtype.ext
    exact splitEval_incl F x
  · intro q
    refine Submodule.Quotient.induction_on _ q (fun x => ?_)
    change I (P (Submodule.Quotient.mk x)) = _
    dsimp only [P,I]
    rw [mapActualDegreeH_mk,mapActualDegreeH_mk]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨⟨-splitHomotopy F x, Submodule.neg_mem _
      (splitH_lowers_grade g F hgF j x.property.1)⟩, ?_⟩
    apply Subtype.ext
    have hx : D x = 0 := x.property.2
    have hh := split_deformation d F hc (x : SplitCartan A)
    change D (splitHomotopy F x) + splitHomotopy F (D x) =
      (x : SplitCartan A) - splitIncl (R := R) (splitEval F x) at hh
    rw [hx,map_zero,add_zero] at hh
    change D (-splitHomotopy F x) =
      splitIncl (R := R) (splitEval F x) - (x : SplitCartan A)
    rw [map_neg,hh,neg_sub]

end CannasHarness.Smooth.Ch30CartanPrincipal
