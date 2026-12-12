import CannasHarness.Chapter07ActualRelativePartialCalculus
import CannasHarness.Chapter07ActualCompactRelativeTimeJets
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Genuine boundary-time flatness propagates to the full within derivative.
No formal jets or assumed mixed-partial identities are used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualRelativeFlatTimeJets
open Chapter07ActualRelativeTimeDerivative Chapter07ActualRelativePartialCalculus
open Chapter07ActualCompactRelativeTimeJets
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "P" => ℝ×E

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actualRelativeTimePartial_eqOn {s : Set ℝ} {U : Set E} {A B : P→V}
    (h : EqOn A B (s×ˢU)) :
    EqOn (actualRelativeTimePartial s A) (actualRelativeTimePartial s B) (s×ˢU) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change derivWithin (fun u=>A (u,x)) s t=derivWithin (fun u=>B (u,x)) s t
  have he : EqOn (fun u : ℝ=>A (u,x)) (fun u : ℝ=>B (u,x)) s :=
    fun u hu=>h (show (u,x)∈s×ˢU from ⟨hu,hx⟩)
  exact derivWithin_congr he (he ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actualRelativeTimeJet_eqOn {s : Set ℝ} {U : Set E} {A B : P→V}
    (h : EqOn A B (s×ˢU)) (n : ℕ) :
    EqOn (actualRelativeTimeJet s A n) (actualRelativeTimeJet s B n) (s×ˢU) := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact actualRelativeTimePartial_eqOn ih

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actualRelativeTimeJet_shift (s : Set ℝ) (A : P→V) (n : ℕ) :
    actualRelativeTimeJet s (actualRelativeTimePartial s A) n=actualRelativeTimeJet s A (n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change actualRelativeTimePartial s (actualRelativeTimeJet s (actualRelativeTimePartial s A) n)=
      actualRelativeTimePartial s (actualRelativeTimeJet s A (n+1))
    rw [ih]

/-- True within-time jets commute with a fixed bounded linear map at
every relative time point. -/
theorem actualRelativeTimeJet_comp_clm {s : Set ℝ} {U : Set E} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU))
    (C : V→L[ℝ]W) (n : ℕ) :
    EqOn (actualRelativeTimeJet s (C ∘ A) n) (C ∘ actualRelativeTimeJet s A n) (s×ˢU) := by
  induction n with
  | zero=>intro z _; rfl
  | succ n ih=>
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    let a := actualRelativeTimeJet s A n
    have ha : ContDiffOn ℝ ∞ a (s×ˢU) := actualRelativeTimeJet_smooth hs hU hA n
    have hd := hasDerivWithinAt_timeSlice ((ha (t,x) ⟨ht,hx⟩).differentiableWithinAt (by simp)) hx
    have hC := ContinuousLinearMap.hasFDerivAt (x:=a (t,x)) C
    have he := (HasFDerivAt.comp_hasDerivWithinAt t hC hd).derivWithin (hs t ht)
    have hD := hd.derivWithin (hs t ht)
    change actualRelativeTimePartial s (actualRelativeTimeJet s (C ∘ A) n) (t,x)=
      C (actualRelativeTimePartial s a (t,x))
    rw [actualRelativeTimePartial_eqOn ih (show (t,x)∈s×ˢU from ⟨ht,hx⟩)]
    exact he.trans (congrArg C hD.symm)

theorem actualRelativeTimeJet_prod {s : Set ℝ} {U : Set E} {A : P→V} {B : P→W}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU))
    (hB : ContDiffOn ℝ ∞ B (s×ˢU)) (n : ℕ) :
    EqOn (actualRelativeTimeJet s (fun z=>(A z,B z)) n)
      (fun z=>(actualRelativeTimeJet s A n z,actualRelativeTimeJet s B n z)) (s×ˢU) := by
  induction n with
  | zero=>intro z _; rfl
  | succ n ih=>
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    let a := actualRelativeTimeJet s A n
    let b := actualRelativeTimeJet s B n
    have ha : ContDiffOn ℝ ∞ a (s×ˢU) := actualRelativeTimeJet_smooth hs hU hA n
    have hb : ContDiffOn ℝ ∞ b (s×ˢU) := actualRelativeTimeJet_smooth hs hU hB n
    have hd := hasDerivWithinAt_timeSlice ((ha (t,x) ⟨ht,hx⟩).differentiableWithinAt (by simp)) hx
    have he := hasDerivWithinAt_timeSlice ((hb (t,x) ⟨ht,hx⟩).differentiableWithinAt (by simp)) hx
    have hP := (hd.prodMk he).derivWithin (hs t ht)
    have hDa := hd.derivWithin (hs t ht)
    have hDb := he.derivWithin (hs t ht)
    change actualRelativeTimePartial s (actualRelativeTimeJet s (fun z=>(A z,B z)) n) (t,x)=
      (actualRelativeTimePartial s a (t,x),actualRelativeTimePartial s b (t,x))
    rw [actualRelativeTimePartial_eqOn ih (show (t,x)∈s×ˢU from ⟨ht,hx⟩)]
    exact hP.trans (congrArg₂ Prod.mk hDa.symm hDb.symm)

theorem actualRelativeTimeJet_space {s : Set ℝ} {U : Set E} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hsc : s⊆closure (interior s))
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU)) (n : ℕ) :
    EqOn (actualRelativeTimeJet s (actualRelativeSpacePartial A) n)
      (actualRelativeSpacePartial (actualRelativeTimeJet s A n)) (s×ˢU) := by
  induction n with
  | zero=>intro z _; rfl
  | succ n ih=>
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    let a := actualRelativeTimeJet s A n
    have ha : ContDiffOn ℝ ∞ a (s×ˢU) := actualRelativeTimeJet_smooth hs hU hA n
    change actualRelativeTimePartial s (actualRelativeTimeJet s (actualRelativeSpacePartial A) n)
      (t,x)=actualRelativeSpacePartial (actualRelativeTimePartial s a) (t,x)
    rw [actualRelativeTimePartial_eqOn ih (show (t,x)∈s×ˢU from ⟨ht,hx⟩)]
    exact actualRelativeTimeSpacePartial_commute hs hsc hU ha ht hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def ActualTimeFlatAt (s : Set ℝ) (a : ℝ) (A : P→V) : Prop :=
  ∀ n x,actualRelativeTimeJet s A n (a,x)=0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actual_timeFlat_partial {s : Set ℝ} {a : ℝ} {A : P→V}
    (h : ActualTimeFlatAt s a A) :
    ActualTimeFlatAt s a (actualRelativeTimePartial s A) := by
  intro n x
  rw [actualRelativeTimeJet_shift]
  exact h (n+1) x

theorem actual_timeFlat_space {s : Set ℝ} {a : ℝ} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hsc : s⊆closure (interior s)) (ha : a∈s)
    (hA : ContDiffOn ℝ ∞ A (s×ˢuniv)) (h : ActualTimeFlatAt s a A) :
    ActualTimeFlatAt s a (actualRelativeSpacePartial A) := by
  intro n x
  rw [actualRelativeTimeJet_space hs hsc isOpen_univ hA n (show (a,x)∈s×ˢuniv from ⟨ha,mem_univ _⟩)]
  change fderiv ℝ (fun y=>actualRelativeTimeJet s A n (a,y)) x=0
  have hZ : (fun y=>actualRelativeTimeJet s A n (a,y))=(fun _=>0) := funext (h n)
  rw [hZ]
  simp

/-- Full genuine within derivative is time-flat under the same
original-time flatness hypothesis. This is the inductive closure
needed to glue a zero extension to arbitrary regularity. -/
theorem actual_timeFlat_fullDerivative {s : Set ℝ} {a : ℝ} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hsc : s⊆closure (interior s)) (ha : a∈s)
    (hA : ContDiffOn ℝ ∞ A (s×ˢuniv)) (h : ActualTimeFlatAt s a A) :
    ActualTimeFlatAt s a (fderivWithin ℝ A (s×ˢuniv)) := by
  let T : P→V := actualRelativeTimePartial s A
  let S : P→(E→L[ℝ]V) := actualRelativeSpacePartial A
  let B : P→(V×(E→L[ℝ]V)) := fun z=>(T z,S z)
  let C₁ : V→L[ℝ](P→L[ℝ]V) := ContinuousLinearMap.smulRightL ℝ P V (ContinuousLinearMap.fst ℝ ℝ E)
  let C₂ : (E→L[ℝ]V)→L[ℝ](P→L[ℝ]V) :=
    (ContinuousLinearMap.compL ℝ P E V).flip (ContinuousLinearMap.snd ℝ ℝ E)
  let C := C₁.comp (ContinuousLinearMap.fst ℝ V (E→L[ℝ]V)) +
    C₂.comp (ContinuousLinearMap.snd ℝ V (E→L[ℝ]V))
  have hT : ContDiffOn ℝ ∞ T (s×ˢuniv) := actualRelativeTimePartial_smooth hs isOpen_univ hA
  have hS : ContDiffOn ℝ ∞ S (s×ˢuniv) := actualRelativeSpacePartial_smooth hs isOpen_univ hA
  have hB : ContDiffOn ℝ ∞ B (s×ˢuniv) := hT.prodMk hS
  have hEq : EqOn (fderivWithin ℝ A (s×ˢuniv)) (C ∘ B) (s×ˢuniv) := by
    rintro ⟨t,x⟩ hz
    apply ContinuousLinearMap.ext
    intro v
    change fderivWithin ℝ A (s×ˢuniv) (t,x) v=v.1 • T (t,x)+S (t,x) v.2
    exact actualRelativeFullDerivative_decompose hs isOpen_univ
      ((hA (t,x) hz).differentiableWithinAt (by simp)) hz.1 hz.2 v
  intro n x
  have hx : (a,x)∈s×ˢuniv := ⟨ha,mem_univ _⟩
  rw [actualRelativeTimeJet_eqOn hEq n hx,actualRelativeTimeJet_comp_clm hs isOpen_univ hB C n hx]
  change C (actualRelativeTimeJet s B n (a,x))=0
  rw [actualRelativeTimeJet_prod hs isOpen_univ hT hS n hx]
  change C (actualRelativeTimeJet s T n (a,x),actualRelativeTimeJet s S n (a,x))=0
  rw [actual_timeFlat_partial h n x,actual_timeFlat_space hs hsc ha hA h n x]
  exact map_zero C

#print axioms actualRelativeTimeJet_comp_clm
#print axioms actualRelativeTimeJet_prod
#print axioms actualRelativeTimeJet_space
#print axioms actual_timeFlat_fullDerivative
end CannasHarness.Chapter07ActualRelativeFlatTimeJets
