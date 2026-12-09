import CannasHarness.CodexAIGCChapter30CircleTransition
import Mathlib.Topology.Instances.Int

/-! Thm 30.8 PDF202:b005–203:b001: fixed-cover Čech class of actual
principal circle transition data, conditional on real continuous lifts.
This is not a global first Chern class or a curvature comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30Chern

section FixedCover
variable {B ι : Type*} [TopologicalSpace B]

def triple (U : ι → Set B) (i j k : ι) := U i ∩ U j ∩ U k

structure IntegerCechTwo (U : ι → Set B) where
  coeff : ι → ι → ι → B → ℤ
  continuous : ∀ i j k, ContinuousOn (coeff i j k) (triple U i j k)
  cocycle : ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    coeff j k l x - coeff i k l x + coeff i j l x - coeff i j k x = 0

structure IntegerCechOne (U : ι → Set B) where
  coeff : ι → ι → B → ℤ
  continuous : ∀ i j, ContinuousOn (coeff i j) (U i ∩ U j)

def IntegerCechOne.d {U : ι → Set B} (b : IntegerCechOne U) (i j k : ι) (x : B) : ℤ :=
  b.coeff j k x - b.coeff i k x + b.coeff i j x

def FixedCoverCechRelation {U : ι → Set B} (a c : IntegerCechTwo U) : Prop :=
  ∃ b : IntegerCechOne U, ∀ i j k x, x ∈ triple U i j k →
    a.coeff i j k x - c.coeff i j k x = b.d i j k x

def fixedCoverCechSetoid (U : ι → Set B) : Setoid (IntegerCechTwo U) where
  r := FixedCoverCechRelation
  iseqv :=
    { refl := fun a => ⟨⟨fun _ _ _ => 0,fun _ _ => continuousOn_const⟩,
        fun i j k x _ => by simp [IntegerCechOne.d]⟩
      symm := by
        rintro a c ⟨b,hb⟩
        refine ⟨⟨fun i j x => -b.coeff i j x,fun i j => (b.continuous i j).neg⟩,?_⟩
        intro i j k x hx
        have he := hb i j k x hx
        dsimp [IntegerCechOne.d] at he ⊢
        omega
      trans := by
        rintro a c e ⟨b,hb⟩ ⟨d,hd⟩
        refine ⟨⟨fun i j x => b.coeff i j x+d.coeff i j x,
          fun i j => (b.continuous i j).add (d.continuous i j)⟩,?_⟩
        intro i j k x hx
        have he := hb i j k x hx
        have hf := hd i j k x hx
        dsimp [IntegerCechOne.d] at he hf ⊢
        omega }

abbrev FixedCoverCechClasses (U : ι → Set B) :=
  Quotient (fixedCoverCechSetoid U)

end FixedCover

variable {D E F P B ι : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  {σ : SmoothAction D Circle E P} {π : P → B}

variable (C : ι → PrincipalChart (F := F) σ π)
def chartPatches : ι → Set B := fun i => (C i).patch

structure RealTransitionLifts where
  coeff : ι → ι → B → ℝ
  continuous : ∀ i j, ContinuousOn (coeff i j) ((C i).patch ∩ (C j).patch)
  lift : ∀ i j x, x ∈ (C i).patch → x ∈ (C j).patch →
    Circle.exp (2*Real.pi*coeff i j x) = transition (C i) (C j) x

variable {C}

def realDefect (a : RealTransitionLifts C) (i j k : ι) (x : B) : ℝ :=
  a.coeff j k x - a.coeff i k x + a.coeff i j x

private theorem realDefect_integer (bundle : IsPrincipalBundle (F := F) σ π)
    (a : RealTransitionLifts C) (i j k : ι) (x : B) (hx : x ∈ triple (chartPatches C) i j k) :
    ∃ m : ℤ, realDefect a i j k x = (m:ℝ) := by
  obtain ⟨m,hm,_⟩ := principalCircleTransition_lifts_integer bundle (C i) (C j) (C k)
    hx.1.1 hx.1.2 hx.2 (a.lift i j x hx.1.1 hx.1.2)
    (a.lift j k x hx.1.2 hx.2) (a.lift i k x hx.1.1 hx.2)
  exact ⟨m,by unfold realDefect; linarith⟩

open Classical in
def integerDefect (bundle : IsPrincipalBundle (F := F) σ π)
    (a : RealTransitionLifts C) (i j k : ι) (x : B) : ℤ :=
  if hx : x ∈ triple (chartPatches C) i j k then (realDefect_integer bundle a i j k x hx).choose else 0

theorem integerDefect_cast (bundle : IsPrincipalBundle (F := F) σ π)
    (a : RealTransitionLifts C) (i j k : ι) (x : B) (hx : x ∈ triple (chartPatches C) i j k) :
    (integerDefect bundle a i j k x : ℝ) = realDefect a i j k x := by
  rw [integerDefect,dif_pos hx]
  exact (realDefect_integer bundle a i j k x hx).choose_spec.symm

private theorem continuous_integer_of_cast {V : Set B} {f : B → ℤ} {g : B → ℝ}
    (hg : ContinuousOn g V) (h : ∀ x ∈ V, (f x : ℝ) = g x) : ContinuousOn f V := by
  apply (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousOn_iff).mpr
  exact hg.congr h

def principalIntegerCechCocycle (bundle : IsPrincipalBundle (F := F) σ π)
    (a : RealTransitionLifts C) : IntegerCechTwo (chartPatches C) where
  coeff := integerDefect bundle a
  continuous i j k := by
    apply continuous_integer_of_cast (g := realDefect a i j k) ?_
      (integerDefect_cast bundle a i j k)
    exact (((a.continuous j k).mono (fun x hx => ⟨hx.1.2,hx.2⟩)).sub
      ((a.continuous i k).mono (fun x hx => ⟨hx.1.1,hx.2⟩))).add
      ((a.continuous i j).mono (fun x hx => hx.1))
  cocycle i j k l x hi hj hk hl := by
    have h₁ := integerDefect_cast bundle a j k l x ⟨⟨hj,hk⟩,hl⟩
    have h₂ := integerDefect_cast bundle a i k l x ⟨⟨hi,hk⟩,hl⟩
    have h₃ := integerDefect_cast bundle a i j l x ⟨⟨hi,hj⟩,hl⟩
    have h₄ := integerDefect_cast bundle a i j k x ⟨⟨hi,hj⟩,hk⟩
    have he : ((integerDefect bundle a j k l x : ℤ) : ℝ) - (integerDefect bundle a i k l x : ℝ) +
        (integerDefect bundle a i j l x : ℝ) - (integerDefect bundle a i j k x : ℝ) = 0 := by
      rw [h₁,h₂,h₃,h₄]
      simp only [realDefect]
      ring
    exact_mod_cast he

private theorem pairDifference_integer (a c : RealTransitionLifts C) (i j : ι) (x : B)
    (hx : x ∈ chartPatches C i ∩ chartPatches C j) : ∃ m : ℤ, a.coeff i j x - c.coeff i j x = (m:ℝ) := by
  have he := (a.lift i j x hx.1 hx.2).trans (c.lift i j x hx.1 hx.2).symm
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp he
  refine ⟨m,?_⟩
  have hp : (2:ℝ)*Real.pi ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  linear_combination hm

open Classical in
def liftChangeOne (a c : RealTransitionLifts C) : IntegerCechOne (chartPatches C) where
  coeff i j x := if hx : x ∈ chartPatches C i ∩ chartPatches C j then (pairDifference_integer a c i j x hx).choose else 0
  continuous i j := by
    apply continuous_integer_of_cast (g := fun x => a.coeff i j x - c.coeff i j x)
      ((a.continuous i j).sub (c.continuous i j))
    intro x hx
    have hx' : x ∈ chartPatches C i ∩ chartPatches C j := hx
    rw [dif_pos hx']
    exact (pairDifference_integer a c i j x hx).choose_spec.symm

theorem liftChangeOne_cast (a c : RealTransitionLifts C) (i j : ι) (x : B)
    (hx : x ∈ chartPatches C i ∩ chartPatches C j) :
    ((liftChangeOne a c).coeff i j x : ℝ) = a.coeff i j x - c.coeff i j x := by
  dsimp only [liftChangeOne]
  rw [dif_pos hx]
  exact (pairDifference_integer a c i j x hx).choose_spec.symm

theorem principalIntegerCechCocycle_change (bundle : IsPrincipalBundle (F := F) σ π)
    (a c : RealTransitionLifts C) :
    FixedCoverCechRelation (principalIntegerCechCocycle bundle a) (principalIntegerCechCocycle bundle c) := by
  refine ⟨liftChangeOne a c,?_⟩
  intro i j k x hx
  have ha := integerDefect_cast bundle a i j k x hx
  have hc := integerDefect_cast bundle c i j k x hx
  have h₁ := liftChangeOne_cast a c j k x ⟨hx.1.2,hx.2⟩
  have h₂ := liftChangeOne_cast a c i k x ⟨hx.1.1,hx.2⟩
  have h₃ := liftChangeOne_cast a c i j x hx.1
  have he : (integerDefect bundle a i j k x : ℝ) - (integerDefect bundle c i j k x : ℝ) =
      ((liftChangeOne a c).coeff j k x : ℝ) - ((liftChangeOne a c).coeff i k x : ℝ) +
        ((liftChangeOne a c).coeff i j x : ℝ) := by
    rw [ha,hc,h₁,h₂,h₃]
    simp only [realDefect]
    ring
  exact_mod_cast he

def principalFixedCoverClass (bundle : IsPrincipalBundle (F := F) σ π)
    (a : RealTransitionLifts C) : FixedCoverCechClasses (chartPatches C) :=
  Quotient.mk _ (principalIntegerCechCocycle bundle a)

theorem principalFixedCoverClass_eq (bundle : IsPrincipalBundle (F := F) σ π)
    (a c : RealTransitionLifts C) :
    principalFixedCoverClass bundle a = principalFixedCoverClass bundle c :=
  Quotient.sound (principalIntegerCechCocycle_change bundle a c)

#print axioms principalIntegerCechCocycle
#print axioms principalIntegerCechCocycle_change
#print axioms principalFixedCoverClass_eq
end CannasHarness.Smooth.Ch30Chern
