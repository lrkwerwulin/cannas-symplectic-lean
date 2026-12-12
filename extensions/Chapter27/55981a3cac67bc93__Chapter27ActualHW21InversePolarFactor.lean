import CannasHarness.Chapter27ActualHW21SymplecticMusical
import CannasHarness.Chapter27ActualHW21PositiveRootSmooth

/-!
# The literal inverse polar factor of a real raised symplectic operator

For a skew injective A, the same given metric makes -A² positive.
Its canonical positive root is invertible, and both it and its true
inverse retain smoothness and intertwiner naturality.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Smooth.Ch27HW21NativePolar
open Ch06RiemannianCoordinates Ch27HW21PositivePolar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def hw21NegSquare (A : Op E) : Op E := -(A*A)

theorem hw21NegSquare_pair (H : Gram E) (A : Op E)
    (hA : ∀ x y, H (A x) y = -H x (A y)) (u v : E) :
    H (hw21NegSquare A u) v = H (A u) (A v) := by
  change H (-(A (A u))) v = _
  rw [map_neg,neg_apply,hA,neg_neg]

theorem hw21NegSquare_metric (H : Gram E) (A : Op E)
    (hH : ∀ x y, H x y = H y x) (hPos : ∀ x, x ≠ 0 → 0 < H x x)
    (hA : ∀ x y, H (A x) y = -H x (A y)) (hI : Injective A) :
    (∀ x y, H (hw21NegSquare A x) y = H x (hw21NegSquare A y)) ∧
      ∀ x, x ≠ 0 → 0 < H (hw21NegSquare A x) x := by
  constructor
  · intro x y
    calc
      H (hw21NegSquare A x) y = H (A x) (A y) := hw21NegSquare_pair H A hA x y
      _ = H (A y) (A x) := hH _ _
      _ = H (hw21NegSquare A y) x := (hw21NegSquare_pair H A hA y x).symm
      _ = H x (hw21NegSquare A y) := hH _ _
  · intro x hx
    rw [hw21NegSquare_pair H A hA x x]
    exact hPos _ (fun z => hx (hI (z.trans A.map_zero.symm)))

theorem hw21NegSquare_locus (H : Gram E) (A : Op E)
    (hH : ∀ x y, H x y = H y x) (hPos : ∀ x, x ≠ 0 → 0 < H x x)
    (hA : ∀ x y, H (A x) y = -H x (A y)) (hI : Injective A) :
    hw21NegSquare A ∈ hw21PositiveMetricLocus E :=
  ⟨hw21GramBilin H,hH,hPos,hw21NegSquare_metric H A hH hPos hA hI⟩

theorem hw21NegSquare_intertwines {A B d : Op E} (h : A*d = d*B) :
    hw21NegSquare A * d = d * hw21NegSquare B := by
  simp only [hw21NegSquare,neg_mul,mul_neg,neg_inj]
  calc
    (A*A)*d = A*(A*d) := mul_assoc _ _ _
    _ = A*(d*B) := congrArg (fun x => A*x) h
    _ = (A*d)*B := (mul_assoc _ _ _).symm
    _ = (d*B)*B := congrArg (fun x => x*B) h
    _ = d*(B*B) := mul_assoc _ _ _

theorem hw21NegSquare_commutes (A : Op E) : hw21NegSquare A * A = A * hw21NegSquare A := by
  simp only [hw21NegSquare,neg_mul,mul_neg,mul_assoc]

theorem hw21Invertible_intertwines_inverse {R S d : Op E}
    (hR : R.IsInvertible) (hS : S.IsInvertible) (h : R*d = d*S) :
    R.inverse * d = d * S.inverse := by
  apply ContinuousLinearMap.ext
  intro x
  apply hR.injective
  change R (R.inverse (d x)) = R (d (S.inverse x))
  have h₀ : R (d (S.inverse x)) = d (S (S.inverse x)) := DFunLike.congr_fun h _
  rw [h₀, hR.self_apply_inverse, hS.self_apply_inverse]

variable [FiniteDimensional ℝ E]

theorem hw21PositiveRoot_invertible {B : Op E} (hB : B ∈ hw21PositiveMetricLocus E) :
    (hw21PositiveRoot B).IsInvertible := by
  obtain ⟨g,hs,hp,ha,hb⟩ := hB
  let R := hw21PositiveRoot B
  have hPos := (hw21PositiveRoot_metric g B hs hp ha hb).2
  have hi : Injective R := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    by_contra hh
    have p := hPos x hh
    change 0 < g (R x) x at p
    rw [hx,map_zero,LinearMap.zero_apply] at p
    exact (lt_irrefl (0:ℝ)) p
  let e := (LinearEquiv.ofInjectiveEndo R.toLinearMap hi).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  ext x
  rfl

/-- The actual smooth inverse of the actual positive root, not an
inverse theorem with a supplied inverse-valued function. -/
theorem hw21PositiveRoot_inverse_family_contDiffOn {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (B : X → Op E)
    (hB : ContDiffOn ℝ ∞ B U) (hPos : MapsTo B U (hw21PositiveMetricLocus E)) :
    ContDiffOn ℝ ∞ (fun x => (hw21PositiveRoot (B x)).inverse) U := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x hx
  have hi := (hw21PositiveRoot_invertible (hPos hx)).contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞)
  exact hi.comp_contDiffWithinAt x (hw21PositiveRoot_family_contDiffOn B hB hPos x hx)

def hw21PolarRotation (A : Op E) : Op E := A * (hw21PositiveRoot (hw21NegSquare A)).inverse

/-- Equation for the signed true polar rotation, including compatibility
with the same ordered form, not its negative. -/
theorem hw21PolarRotation_properties (H Ω : Gram E) (A : Op E)
    (hH : ∀ x y, H x y = H y x) (hPos : ∀ x, x ≠ 0 → 0 < H x x)
    (hA : ∀ x y, H (A x) y = -H x (A y)) (hI : Injective A)
    (hΩ : ∀ x y, H (A x) y = Ω x y) :
    let J := hw21PolarRotation A
    (J*J = -1) ∧
      (∀ x y, Ω x (J y) = H (hw21PositiveRoot (hw21NegSquare A) x) y) ∧
      (∀ x y, Ω x (J y) = Ω y (J x)) ∧ ∀ x, x ≠ 0 → 0 < Ω x (J x) := by
  let B := hw21NegSquare A
  let R := hw21PositiveRoot B
  let K := R.inverse
  let J := hw21PolarRotation A
  have hB : B ∈ hw21PositiveMetricLocus E := hw21NegSquare_locus H A hH hPos hA hI
  have hs := hw21PositiveMetricLocus_spectrum hB
  have hr := hw21PositiveRoot_invertible hB
  have hR : R*R = B := (hw21PositiveRoot_spec B hs).1
  have hRK : R*K = 1 := hr.self_comp_inverse
  have hRA : R*A = A*R := hw21PositiveRoot_intertwines hs hs A (hw21NegSquare_commutes A)
  have hKA : K*A = A*K := hw21Invertible_intertwines_inverse hr hr hRA
  have hm := hw21NegSquare_metric H A hH hPos hA hI
  have hRp := hw21PositiveRoot_metric (hw21GramBilin H) B hH hPos hm.1 hm.2
  have hJ : J*J = -1 := by
    change (A*K)*(A*K) = -1
    calc
      (A*K)*(A*K) = A*((K*A)*K) := by simp only [mul_assoc]
      _ = A*((A*K)*K) := by rw [hKA]
      _ = (A*A)*(K*K) := by simp only [mul_assoc]
      _ = -(B*(K*K)) := by simp only [B,hw21NegSquare,neg_mul,neg_neg]
      _ = -(R*(R*K)*K) := by rw [← hR]; simp only [mul_assoc]
      _ = -1 := by rw [hRK,mul_one,hRK]
  have hJp (x y : E) : Ω x (J y) = H (R x) y := by
    calc
      Ω x (J y) = H (A x) (A (K y)) := (hΩ x _).symm
      _ = H (B x) (K y) := (hw21NegSquare_pair H A hA x (K y)).symm
      _ = H (R (R x)) (K y) := by rw [← hR]; rfl
      _ = H (R x) (R (K y)) := hRp.1 (R x) (K y)
      _ = H (R x) y := by rw [hr.self_apply_inverse y]
  refine ⟨hJ,hJp,?_,?_⟩
  · intro x y
    rw [hJp,hJp]
    exact (hRp.1 x y).trans (hH _ _)
  · intro x hx
    rw [hJp]
    exact hRp.2 x hx

/-- The actual polar rotation is covariant under every operator
intertwiner between two positive original data, with no common metric. -/
theorem hw21PolarRotation_intertwines {A B d : Op E}
    (hA : hw21NegSquare A ∈ hw21PositiveMetricLocus E)
    (hB : hw21NegSquare B ∈ hw21PositiveMetricLocus E) (h : A*d = d*B) :
    hw21PolarRotation A * d = d * hw21PolarRotation B := by
  have hR := hw21PositiveRoot_intertwines (hw21PositiveMetricLocus_spectrum hA)
    (hw21PositiveMetricLocus_spectrum hB) d (hw21NegSquare_intertwines h)
  have hK := hw21Invertible_intertwines_inverse (hw21PositiveRoot_invertible hA)
    (hw21PositiveRoot_invertible hB) hR
  rw [hw21PolarRotation,hw21PolarRotation,mul_assoc,hK,←mul_assoc,h,mul_assoc]

theorem hw21PolarRotation_family_contDiffOn {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (A : X → Op E)
    (hA : ContDiffOn ℝ ∞ A U)
    (hPos : MapsTo (fun x => hw21NegSquare (A x)) U (hw21PositiveMetricLocus E)) :
    ContDiffOn ℝ ∞ (fun x => hw21PolarRotation (A x)) U := by
  have hB : ContDiffOn ℝ ∞ (fun x => hw21NegSquare (A x)) U := (hA.mul hA).neg
  exact hA.mul (hw21PositiveRoot_inverse_family_contDiffOn _ hB hPos)

#print axioms hw21NegSquare_locus
#print axioms hw21PositiveRoot_invertible
#print axioms hw21PositiveRoot_inverse_family_contDiffOn
#print axioms hw21PolarRotation_properties
#print axioms hw21PolarRotation_intertwines
#print axioms hw21PolarRotation_family_contDiffOn
end CannasHarness.Smooth.Ch27HW21NativePolar
