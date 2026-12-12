import CannasHarness.Chapter28ActualCommonSignedMomentComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Topology
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
open CannasHarness.Chapter28ActualAffineMixedChartReadout
open CannasHarness.Chapter28ActualAffineMixedChartEquivariance
open CannasHarness.Chapter28ActualCommonSignedMomentComparison
namespace RawActualCommonSignedMomentComparison

abbrev Z := SignedCell ℝ (Fin 1) (Fin 1)
abbrev Y := Fin 1→ℝ
abbrev W := Fin 1→ℂ

def free (y:Y) : ℝ→L[ℝ]ℝ := y 0 • ContinuousLinearMap.id ℝ ℝ
def corr (w:W) : ℝ→L[ℝ]ℝ := Complex.normSq (w 0) • ContinuousLinearMap.id ℝ ℝ
def moment (z:Z) : ℝ→L[ℝ]ℝ := free z.2.1+corr z.2.2
def p : Z := (0,0,0)
def move (z:Z) : Z := (z.1+2,z.2.1,-z.2.2)
def c₀ : OpenPartialHomeomorph Z Z := OpenPartialHomeomorph.refl Z

theorem corr_continuous : Continuous corr :=
  (Complex.continuous_normSq.comp (continuous_apply 0)).smul continuous_const

def signedChart : OpenPartialHomeomorph Z Z :=
  actualAffineSignedChart (ContinuousLinearEquiv.refl ℝ Y) (ContinuousLinearEquiv.refl ℝ W)
    corr (fun _ : Fin 1↦(1:ℝ)) corr_continuous c₀

theorem actual_nontrivial_phase_and_shear :
    let z : Z := (1,fun _=>4,fun _=>1)
    let w : Z := (3,fun _=>4,fun _=>-1)
    w∈signedChart.source ∧ signedChart w=move (signedChart z) ∧ (signedChart w).2.1 0=3 := by
  dsimp only
  have hz : (1,(fun _ : Fin 1=>4),(fun _ : Fin 1=>1))∈signedChart.source := by
    simp [signedChart,actualAffineSignedChart,c₀]
  have hm := actualAffineSignedChart_transports_action c₀ moment p free corr
    (fun g : ℝ↦g+2) (fun w : W↦ -w) move
    (ContinuousLinearEquiv.refl ℝ Y) (ContinuousLinearEquiv.refl ℝ W) (fun _ : Fin 1↦(1:ℝ))
    corr_continuous (fun w : W↦ -w) (fun _↦rfl)
    (by intro z hz; simp [c₀]) (by intro z hz; rfl)
    (by
      intro z
      change free z.2.1+Complex.normSq (-(z.2.2 0)) • ContinuousLinearMap.id ℝ ℝ=
        free z.2.1+Complex.normSq (z.2.2 0) • ContinuousLinearMap.id ℝ ℝ
      rw [Complex.normSq_neg])
    (by
      intro z hz
      have hp : moment p=0 := by simp [moment,p,free,corr]
      change moment z-moment p=_
      rw [hp,sub_zero]
      rfl)
    (1,(fun _ : Fin 1=>4),(fun _ : Fin 1=>1)) hz
  have hw : (move (1,(fun _ : Fin 1=>4),(fun _ : Fin 1=>1)))=
      (3,(fun _ : Fin 1=>4),(fun _ : Fin 1=>-1)) := by
    apply Prod.ext
    · change (1:ℝ)+2=3
      norm_num
    · rfl
  change move (1,(fun _ : Fin 1=>4),(fun _ : Fin 1=>1))∈signedChart.source ∧
    signedChart (move (1,(fun _ : Fin 1=>4),(fun _ : Fin 1=>1)))=
      move (signedChart (1,(fun _ : Fin 1=>4),(fun _ : Fin 1=>1))) at hm
  rw [hw] at hm
  refine ⟨hm.1,hm.2,?_⟩
  change (4:ℝ)-Complex.normSq (-1:ℂ)*1=3
  rw [Complex.normSq_neg,Complex.normSq_one]
  norm_num

def twoMoment (z:Z) : (ℝ×ℝ)→L[ℝ]ℝ :=
  (z.2.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    Complex.normSq (z.2.2 0) • ContinuousLinearMap.snd ℝ ℝ ℝ

def pairFree (_:Fin 1) : ℝ×ℝ := (1,0)
def pairActive (b:Fin 1→ℤ) : ℝ×ℝ := (0,b 0)

theorem pairFullSpan : Submodule.span ℝ (range pairFree∪range pairActive)=⊤ := by
  apply top_unique
  intro v _
  have ha : (1,0)∈Submodule.span ℝ (range pairFree∪range pairActive) :=
    Submodule.subset_span (Or.inl ⟨0,rfl⟩)
  have hb : (0,1)∈Submodule.span ℝ (range pairFree∪range pairActive) :=
    Submodule.subset_span (Or.inr ⟨fun _↦1,by simp [pairActive]⟩)
  have he : v.1 • ((1,0):ℝ×ℝ)+v.2 • ((0,1):ℝ×ℝ)=v := by
    rcases v with ⟨v,w⟩
    simp
  rw [←he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)

def reflected : Z ≃ₜ Z where
  toFun z := (-z.1,z.2)
  invFun z := (-z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

def modelA : OpenPartialHomeomorph Z Z :=
  OpenPartialHomeomorph.ofSet {z|(-2:ℝ)<z.1} (isOpen_lt continuous_const continuous_fst)

def modelB : OpenPartialHomeomorph Z Z :=
  reflected.toOpenPartialHomeomorph.restrOpen {z|z.1<(2:ℝ)} (isOpen_lt continuous_fst continuous_const)

def rawComparison := actualCommonSignedComparison modelA modelB

theorem rawTwoMoment_free (z:Z) (j:Fin 1) :
    twoMoment z (pairFree j)-twoMoment p (pairFree j)=z.2.1 j := by
  have h : j=0 := Subsingleton.elim _ _
  subst j
  simp [twoMoment,p,pairFree]

theorem rawTwoMoment_active (z:Z) (b:Fin 1→ℤ) :
    twoMoment z (pairActive b)-twoMoment p (pairActive b)=
      -((1:ℝ)*∑i:Fin 1,(b i:ℝ)*Complex.normSq (z.2.2 i)) := by
  simp [twoMoment,p,pairActive,mul_comm]

theorem actual_two_charts_full_native_moment :
    let z : Z := (1,fun _=>2,fun _=>3)
    let zOut : Z := (-1,fun _=>2,fun _=>3)
    z∈rawComparison.source ∧ rawComparison z=zOut ∧ twoMoment (rawComparison z)=twoMoment z := by
  dsimp only
  let z : Z := (1,fun _=>2,fun _=>3)
  have hs₀ : z∈modelA.source := by
    change (-2:ℝ)<1
    norm_num
  have hs₁ : z∈modelB.source := by
    rw [modelB,OpenPartialHomeomorph.restrOpen_source]
    change z∈(Set.univ:Set Z)∩{z|z.1<(2:ℝ)}
    refine ⟨mem_univ _,?_⟩
    change (1:ℝ)<2
    norm_num
  have hc := actualCommonSignedComparison_at_chart modelA modelB z hs₀ hs₁
  refine ⟨hc.1,hc.2,?_⟩
  apply actualCommonSignedComparison_moment modelA modelB twoMoment twoMoment p p
    pairFree pairActive 1 rfl pairFullSpan
  · intro y hy j
    exact rawTwoMoment_free y j
  · intro y hy j
    exact rawTwoMoment_free y j
  · intro y hy b
    exact rawTwoMoment_active y b
  · intro y hy b
    exact rawTwoMoment_active y b
  · exact hc.1

end RawActualCommonSignedMomentComparison

#print axioms CannasHarness.Chapter28ActualAffineMixedChartEquivariance.actualAffineQuadratic_invariant_on_source
#print axioms CannasHarness.Chapter28ActualAffineMixedChartEquivariance.actualAffineSignedChart_transports_action
#print axioms CannasHarness.Chapter28ActualCommonSignedMomentComparison.actualCommonSignedComparison_source_iff
#print axioms CannasHarness.Chapter28ActualCommonSignedMomentComparison.actualCommonSignedComparison_at_chart
#print axioms CannasHarness.Chapter28ActualCommonSignedMomentComparison.actualCommonSignedComparison_entire_center
#print axioms CannasHarness.Chapter28ActualCommonSignedMomentComparison.actualCommonSignedComparison_equivariant
#print axioms CannasHarness.Chapter28ActualCommonSignedMomentComparison.actualCommonSignedComparison_moment
#print axioms RawActualCommonSignedMomentComparison.actual_nontrivial_phase_and_shear
#print axioms RawActualCommonSignedMomentComparison.actual_two_charts_full_native_moment

