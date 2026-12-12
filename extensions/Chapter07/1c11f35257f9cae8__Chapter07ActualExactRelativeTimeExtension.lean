import CannasHarness.Chapter07ActualFlatLeftExtension
import CannasHarness.Chapter07ActualParametricBorelRealization

/-! Genuine joint smooth extension of the SAME original relative family
on [0,1]×E. Both endpoints are extended using their actual compact
spatial time jets and the true smooth flat gluing theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualExactRelativeTimeExtension
open Chapter07ActualCompactRelativeTimeJets Chapter07ActualRelativeFlatTimeJets
open Chapter07ActualFlatLeftExtension Chapter07ActualParametricBorelRealization
universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ×E
local notation "I" => Icc (0:ℝ) 1
local notation "D" => Set.prod (Icc (0:ℝ) 1) (univ : Set E)
local notation "OL" => Set.prod (Iio (1:ℝ)) (univ : Set E)
local notation "OR" => Set.prod (Ioi (0:ℝ)) (univ : Set E)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actualTimeJet_eq_iteratedDerivWithin (s : Set ℝ) (F : P→V) (n : ℕ) (x : E) :
    (fun t=>actualRelativeTimeJet s F n (t,x))=iteratedDerivWithin n (fun t=>F (t,x)) s := by
  induction n with
  | zero=>rw [iteratedDerivWithin_zero]; rfl
  | succ n ih=>
    change derivWithin (fun t=>actualRelativeTimeJet s F n (t,x)) s=
      iteratedDerivWithin (n+1) (fun t=>F (t,x)) s
    rw [ih,iteratedDerivWithin_succ]

theorem actualTimeJet_globallySmooth {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {G : P→V} (hG : ContDiff ℝ ∞ G) (n : ℕ) {t : ℝ} (ht : t∈s) (x : E) :
    actualRelativeTimeJet s G n (t,x)=iteratedDeriv n (fun u=>G (u,x)) t := by
  have hIns : ContDiff ℝ ∞ (fun u : ℝ=>(u,x)) := contDiff_id.prodMk contDiff_const
  have hg : ContDiff ℝ ∞ (fun u=>G (u,x)) := hG.comp hIns
  have hn : (n:ℕ∞ω)≤∞ := WithTop.coe_le_coe.mpr le_top
  have h := congrFun (actualTimeJet_eq_iteratedDerivWithin s G n x) t
  exact h.trans (iteratedDerivWithin_eq_iteratedDeriv hs (hg.contDiffAt.of_le hn) ht)

theorem actualTimeJet_sub {s : Set ℝ} {U : Set E} {A B : P→V}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A (s×ˢU)) (hB : ContDiffOn ℝ ∞ B (s×ˢU))
    (n : ℕ) {z : P} (hz : z∈s×ˢU) :
    actualRelativeTimeJet s (A-B) n z=actualRelativeTimeJet s A n z-actualRelativeTimeJet s B n z := by
  let L : (V×V)→L[ℝ]V := ContinuousLinearMap.fst ℝ V V-ContinuousLinearMap.snd ℝ V V
  have h := actualRelativeTimeJet_comp_clm hs hU (hA.prodMk hB) L n hz
  change actualRelativeTimeJet s (A-B) n z = L (actualRelativeTimeJet s (fun q=>(A q,B q)) n z) at h
  rw [actualRelativeTimeJet_prod hs hU hA hB n hz] at h
  exact h

variable [CompleteSpace V]

/-- True smooth left extension up to the opposite endpoint, retaining
the original values over the entire original closed time interval.
The smoothness domain is explicitly open and includes t=0. -/
theorem exists_actual_relative_left_extension {K : Set E} (hK : IsCompact K)
    (F : P→V) (hF : ContDiffOn ℝ ∞ F D) (hZero : ∀ t x,x∉K→F (t,x)=0) :
    ∃ L : P→V,ContDiffOn ℝ ∞ L OL ∧ EqOn L F D := by
  have ht0 : (0:ℝ)∈I := by norm_num
  let a : ℕ→E→V := fun n x=>actualRelativeTimeJet I F n (0,x)
  have hPre (n : ℕ) : ContDiff ℝ ∞ (a n) ∧ HasCompactSupport (a n) :=
    let h := actualRelativeTimeJet_spatial_smooth_compact actual_intervalUniqueDiff hK hF
      (fun t _ x hx=>hZero t x hx) n ht0
    ⟨h.1,h.2.1⟩
  obtain ⟨G,hG,hJet⟩ := actual_parametric_borel_exact_timeJets a
    (fun n=>(hPre n).1) (fun n=>(hPre n).2)
  let H := F-G
  have hH : ContDiffOn ℝ ∞ H D := hF.sub hG.contDiffOn
  have hFlat : ActualTimeFlatAt I 0 H := by
    intro n x
    rw [show H=F-G from rfl,actualTimeJet_sub actual_intervalUniqueDiff isOpen_univ hF hG.contDiffOn n
          (show (0,x)∈D from ⟨ht0,mem_univ _⟩),
        actualTimeJet_globallySmooth actual_intervalUniqueDiff hG n ht0 x]
    change a n x - iteratedDeriv n (fun t=>G (t,x)) 0=0
    rw [hJet n x,sub_self]
  have hExt := leftZeroExtension_contDiffOn hH hFlat
  refine ⟨G+leftZeroExtension H,hG.contDiffOn.add hExt,?_⟩
  intro z hz
  change G z + (if 0≤z.1 then H z else 0)=F z
  rw [if_pos hz.1.1]
  change G z + (F z-G z)=F z
  abel

/-- Genuine jointly smooth extension to all real time, preserving
EVERY original value for the SAME original t∈[0,1]. The overlap of
the two independently extended endpoint families is the given F. -/
theorem exists_actual_exact_model_time_extension {K : Set E} (hK : IsCompact K)
    (F : P→V) (hF : ContDiffOn ℝ ∞ F D) (hZero : ∀ t x,x∉K→F (t,x)=0) :
    ∃ G : P→V,ContDiff ℝ ∞ G ∧ EqOn G F D := by
  obtain ⟨L,hL,hLF⟩ := exists_actual_relative_left_extension hK F hF hZero
  let τ : P→P := fun z=>(1-z.1,z.2)
  have hτ : ContDiff ℝ ∞ τ := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hτD : MapsTo τ D D := by
    rintro ⟨t,x⟩ ⟨⟨ht0,ht1⟩,_⟩
    exact ⟨⟨sub_nonneg.mpr ht1,sub_le_self _ ht0⟩,mem_univ _⟩
  have hτI : ∀ z,τ (τ z)=z := by
    rintro ⟨t,x⟩
    change (1-(1-t),x)=(t,x)
    simp
  obtain ⟨R₀,hR₀,hRF₀⟩ := exists_actual_relative_left_extension hK (F ∘ τ)
    (hF.comp hτ.contDiffOn hτD) (fun t x hx=>hZero (1-t) x hx)
  let R := R₀ ∘ τ
  have hR : ContDiffOn ℝ ∞ R OR :=
    hR₀.comp hτ.contDiffOn (fun z hz=>⟨by
      change 1-z.1<1
      exact sub_lt_self _ hz.1,mem_univ _⟩)
  have hRF : EqOn R F D := by
    intro z hz
    exact (hRF₀ (hτD hz)).trans (congrArg F (hτI z))
  let G : P→V := fun z=>if z.1≤1/2 then L z else R z
  have hGL : EqOn G L OL := by
    intro z hz
    by_cases hT : z.1≤1/2
    · exact if_pos hT
    · have hzD : z∈D := ⟨⟨by linarith,hz.1.le⟩,mem_univ _⟩
      exact (if_neg hT).trans ((hRF hzD).trans (hLF hzD).symm)
  have hGR : EqOn G R OR := by
    intro z hz
    by_cases hT : z.1≤1/2
    · have hzD : z∈D := ⟨⟨hz.1.le,by linarith⟩,mem_univ _⟩
      exact (if_pos hT).trans ((hLF hzD).trans (hRF hzD).symm)
    · exact if_neg hT
  refine ⟨G,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases ht : z.1<1
    · have hz : z∈OL := ⟨ht,mem_univ _⟩
      have hzN := (isOpen_Iio.prod isOpen_univ).mem_nhds hz
      exact (hL.contDiffAt hzN).congr_of_eventuallyEq (by
        filter_upwards [hzN] with y hy
        exact hGL hy)
    · have hz : z∈OR := ⟨(show (0:ℝ)<1 by norm_num).trans_le (le_of_not_gt ht),mem_univ _⟩
      have hzN := (isOpen_Ioi.prod isOpen_univ).mem_nhds hz
      exact (hR.contDiffAt hzN).congr_of_eventuallyEq (by
        filter_upwards [hzN] with y hy
        exact hGR hy)
  · intro z hz
    by_cases hT : z.1≤1/2
    · exact (if_pos hT).trans (hLF hz)
    · exact (if_neg hT).trans (hRF hz)

#print axioms actualTimeJet_globallySmooth
#print axioms actualTimeJet_sub
#print axioms exists_actual_relative_left_extension
#print axioms exists_actual_exact_model_time_extension
end CannasHarness.Chapter07ActualExactRelativeTimeExtension
