import CannasHarness.Chapter07ActualRelativeFlatTimeJets

/-! Actual two-sided gluing at zero of an original relative family
having all its true time jets zero. The derivative is obtained by
gluing the genuine one-sided derivatives; higher smoothness comes
from propagation of time-flatness to the full within derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualFlatLeftExtension
open Chapter07ActualRelativePartialCalculus Chapter07ActualRelativeFlatTimeJets
universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ×E
local notation "I" => Icc (0:ℝ) 1
local notation "D" => Set.prod (Icc (0:ℝ) 1) (univ : Set E)
local notation "O" => Set.prod (Iio (1:ℝ)) (univ : Set E)

def leftZeroExtension (A : P→V) : P→V :=
  fun z=>if 0≤z.1 then A z else 0

theorem actual_intervalUniqueDiff : UniqueDiffOn ℝ I := by
  apply uniqueDiffOn_convex (convex_Icc 0 1)
  rw [interior_Icc]
  exact ⟨1/2,by norm_num⟩

theorem actual_interval_deep : I⊆closure (interior I) := by
  rw [closure_interior_Icc zero_ne_one]

/-- The full actual derivative of the glued extension is the same
zero extension of the genuine derivative from the original product. -/
theorem leftZeroExtension_hasFDerivAt {A : P→V} (hA : ContDiffOn ℝ ∞ A D)
    (hFlat : ActualTimeFlatAt I 0 A) {z : P} (hz : z∈O) :
    HasFDerivAt (leftZeroExtension A)
      (leftZeroExtension (fderivWithin ℝ A D) z) z := by
  rcases z with ⟨t,x⟩
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have hN : (Iio (0:ℝ)×ˢ(univ : Set E))∈𝓝 (t,x) :=
      (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩
    have hEq : leftZeroExtension A =ᶠ[𝓝 (t,x)] (fun _=>0) := by
      filter_upwards [hN] with u hu
      exact if_neg (not_le_of_gt hu.1)
    have hD : leftZeroExtension (fderivWithin ℝ A D) (t,x)=0 := if_neg (not_le_of_gt ht)
    rw [hD]
    exact (hasFDerivAt_const (𝕜:=ℝ) (x:=(t,x)) (c:=(0:V))).congr_of_eventuallyEq hEq
  · have ht0 : (0 : ℝ)∈I := by norm_num
    have hxD : (0,x)∈D := ⟨ht0,mem_univ _⟩
    have hD0 : fderivWithin ℝ A D (0,x)=0 :=
      actual_timeFlat_fullDerivative actual_intervalUniqueDiff actual_interval_deep ht0 hA hFlat 0 x
    have hD : HasFDerivWithinAt A (0 : P→L[ℝ]V) D (0,x) := by
      rw [←hD0]
      exact ((hA (0,x) hxD).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hEqR : Set.EqOn (leftZeroExtension A) A D := by
      intro u hu
      exact if_pos hu.1.1
    have hRight := hD.congr (fun u hu=>hEqR hu) (hEqR hxD)
    let Q := Iic (0:ℝ)×ˢ(univ : Set E)
    have hEqL : Set.EqOn (leftZeroExtension A) (fun _=>0) Q := by
      rintro ⟨u,y⟩ ⟨hu,_⟩
      change u≤0 at hu
      by_cases hn : 0≤u
      · have he : u=0 := le_antisymm hu hn
        rw [he]
        exact (if_pos (by simp)).trans (hFlat 0 y)
      · exact if_neg hn
    have hLeft : HasFDerivWithinAt (leftZeroExtension A) (0 : P→L[ℝ]V) Q (0,x) :=
      (hasFDerivWithinAt_const (𝕜:=ℝ) (x:=(0,x)) (c:=(0:V)) (s:=Q)).congr
        (fun u hu=>hEqL hu) (hEqL (show (0,x)∈Q from ⟨by simp,mem_univ _⟩))
    have hN : D∪Q∈𝓝 (0,x) := by
      apply mem_of_superset ((isOpen_Iio.prod isOpen_univ).mem_nhds
        (show (0,x)∈O from ⟨by norm_num,mem_univ _⟩))
      intro u hu
      by_cases hn : u.1≤0
      · exact Or.inr ⟨hn,mem_univ _⟩
      · exact Or.inl ⟨⟨(lt_of_not_ge hn).le,hu.1.le⟩,mem_univ _⟩
    have hc : leftZeroExtension (fderivWithin ℝ A D) (0,x)=0 :=
      (if_pos (by simp)).trans hD0
    rw [hc]
    exact (hRight.union hLeft).hasFDerivAt hN
  · have hN : D∈𝓝 (t,x) := by
      apply mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t,x)∈Ioo (0:ℝ) 1×ˢ(univ:Set E) from ⟨⟨ht,hz.1⟩,mem_univ _⟩))
      intro u hu
      exact ⟨⟨hu.1.1.le,hu.1.2.le⟩,mem_univ _⟩
    have htD : (t,x)∈D := ⟨⟨ht.le,hz.1.le⟩,mem_univ _⟩
    have hD : HasFDerivAt A (fderivWithin ℝ A D (t,x)) (t,x) :=
      (((hA (t,x) htD).differentiableWithinAt (by simp)).hasFDerivWithinAt).hasFDerivAt hN
    have hEq : leftZeroExtension A =ᶠ[𝓝 (t,x)] A := by
      filter_upwards [hN] with u hu
      exact if_pos hu.1.1
    have hc : leftZeroExtension (fderivWithin ℝ A D) (t,x)=fderivWithin ℝ A D (t,x) :=
      if_pos ht.le
    rw [hc]
    exact hD.congr_of_eventuallyEq hEq

/-- Induction simultaneously over all normed codomains in the same
universe, permitting iteration on the actual continuous linear-map
valued derivative. -/
theorem leftZeroExtension_contDiffOn_nat (n : ℕ) {A : P→V} (hA : ContDiffOn ℝ ∞ A D)
    (hFlat : ActualTimeFlatAt I 0 A) :
    ContDiffOn ℝ n (leftZeroExtension A) O := by
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro z hz
    exact (leftZeroExtension_hasFDerivAt hA hFlat hz).continuousAt.continuousWithinAt
  | succ n ih =>
    let B := fderivWithin ℝ A D
    have hB : ContDiffOn ℝ ∞ B D :=
      hA.fderivWithin (actual_intervalUniqueDiff.prod uniqueDiffOn_univ) (by rw [ENat.coe_top_add_one])
    have hf : ActualTimeFlatAt I 0 B :=
      actual_timeFlat_fullDerivative actual_intervalUniqueDiff actual_interval_deep
        (by norm_num) hA hFlat
    have hBO : ContDiffOn ℝ n (leftZeroExtension B) O := ih hB hf
    have hO : IsOpen O := isOpen_Iio.prod isOpen_univ
    have hDer : ∀z∈O,HasFDerivAt (leftZeroExtension A) (leftZeroExtension B z) z :=
      fun _ hz=>leftZeroExtension_hasFDerivAt hA hFlat hz
    have hF : ContDiffOn ℝ n (fderivWithin ℝ (leftZeroExtension A) O) O :=
      hBO.congr (fun z hz=>by
        rw [fderivWithin_of_mem_nhds (hO.mem_nhds hz)]
        exact (hDer z hz).fderiv)
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hO.uniqueDiffOn]
    refine ⟨fun z hz=>(hDer z hz).differentiableAt.differentiableWithinAt, ?_,hF⟩
    simp

/-- The actual zero extension is jointly C∞ in time and model space
on the true left open collar, with no arbitrary outside-time values. -/
theorem leftZeroExtension_contDiffOn {A : P→V} (hA : ContDiffOn ℝ ∞ A D)
    (hFlat : ActualTimeFlatAt I 0 A) :
    ContDiffOn ℝ ∞ (leftZeroExtension A) O := by
  apply contDiffOn_iff_forall_nat_le.mpr
  intro n _
  exact leftZeroExtension_contDiffOn_nat n hA hFlat

#print axioms leftZeroExtension_hasFDerivAt
#print axioms leftZeroExtension_contDiffOn_nat
#print axioms leftZeroExtension_contDiffOn
end CannasHarness.Chapter07ActualFlatLeftExtension
