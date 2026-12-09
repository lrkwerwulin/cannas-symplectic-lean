import CannasHarness.CanonicalLevelEvenMorse
import CannasHarness.RelativeLevelHomeomorph
import CannasHarness.SignedNormalBlocks
import CannasHarness.CodexAIGCChapter27SignedSectionChart
import CannasHarness.CodexAIGCChapter27SignedCentralGerms

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace QuadraticForm
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27CriticalPartialSignedBox

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualMomentMultiplier
open Ch27ActualSplitLevel Ch27SplitLevelMorse Ch27ActualChartNormalCompare
open Ch27ActualNormalDescent Ch27NativeRangeHessian Ch27RangedInertiaParity
open CannasHarness.Chapter27PartialKernelProduct

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

open Ch27CanonicalLevelEvenMorse
open CannasHarness.Linear.Ch27SignedNormalBlocks
open CannasHarness.Chapter27SignedHeightInterval CannasHarness.Chapter27LocalHeightSigns
open CannasHarness.Chapter27SignedSectionChart CannasHarness.Chapter27SignedCentralGerms

/-- The true fixed partial level has signed height boxes at critical points.
Both intrinsic sides are uniform along each box's whole central slice. -/
theorem actual_critical_partial_signed_box {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (L : E →L[ℝ] (I → ℝ)),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) →
      Surjective L →
      (∀ v ∈ L.ker, fderiv ℝ (componentInChart μ X p) (chartAt E p p) v = 0) →
      let S : Set M := {q | ∀ i, μ q (Y i) = μ p (Y i)}
      let pS : S := ⟨p, fun _ ↦ rfl⟩
      let H : S → ℝ := fun q ↦ μ (q : M) X
      ∃ pos neg : Prop, ∀ W : Set S, IsOpen W → pS ∈ W →
        ∃ (U : Set S) (r : ℝ), 0 < r ∧ IsOpen U ∧ pS ∈ U ∧ U ⊆ W ∧
          IsPathConnected U ∧
          H '' U = (fun t : ℝ ↦ H pS + t) '' signedHeightInterval pos neg r ∧
          (∃ σ : ℝ → S, ContinuousOn σ (H '' U) ∧ σ (H pS) = pS ∧
            ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
          (∀ t : ℝ, {q ∈ U | H q = t}.Nonempty → IsPathConnected {q ∈ U | H q = t}) ∧
          ∀ q ∈ U, H q = H pS →
            (HasLocalRight H q ↔ pos) ∧ (HasLocalLeft H q ↔ neg) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p L hL hsur hcrit
  dsimp only
  obtain ⟨a,κ,hκp,hκ0,σ,e,m,τ,qNondeg,qPos,qNeg,_hes,he,he0,_hfe,_hie,_hp,
    hlev,hmem,hm0,hm00,_hmS,_hmI,hτ,hform⟩ :=
    actual_corrected_partial_level_morse_even n ψ w μ hm hψ X Y p L hL hsur hcrit
  let Z := X - ∑ i, a i • Y i
  let D := fderiv ℝ (fundamentalInChart ψ Z p) (chartAt E p p)
  let K := D.ker
  let N := D.toLinearMap.range
  let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
  let h : K × N → ℝ := fun y ↦ μ (κ.symm y) Z
  let Q := (1 / 2 : ℝ) • LinearMap.BilinMap.toQuadraticMap
    (normalBilinear (fderiv ℝ (fderiv ℝ h) 0))
  let A := fderiv ℝ f 0
  let T := tangentKernel A
  let F : M → I → ℝ := fun q i ↦ μ q (Y i)
  have hκinv : κ.symm (0 : K × N) = p :=
    (congrArg κ.symm hκ0).symm.trans (κ.left_inv hκp)
  have hlev' : ∀ y ∈ e.source, F (κ.symm y) = F p ↔ e y ∈ A.ker := by
    intro y hy
    have ht := hlev y hy
    change F (κ.symm y) = F (κ.symm (0 : K × N)) ↔ e y ∈ A.ker at ht
    rwa [hκinv] at ht
  have hbase : ((σ (0 : T × N)).val : K × N) = e (κ p) := by
    rw [hκ0, he0, map_zero]
    rfl
  have he' : κ p ∈ e.source := hκ0 ▸ he
  obtain ⟨c,hpc,hc0,hc⟩ :=
    CannasHarness.Topology.Ch27RelativeLevel.composedLevelChart
      κ e (A.ker : Set (K × N)) σ.toHomeomorph m F (fun q ↦ μ q X) p (0 : T × N)
      hκp he' hbase hm0 hlev' (fun x ↦ Q x.2) (by
        intro y hy _
        have ht := (hform y hy).2.2
        change μ (κ.symm (e.symm (σ y).val)) X - μ p X = Q (m y).2
        exact ht.trans (congrArg ((1 / 2 : ℝ) * ·) (hτ (m y).2 (m y).2).symm))
  let S : Set M := {q | ∀ i, μ q (Y i) = μ p (Y i)}
  have hs : S = {q | F q = F p} := by
    ext q
    exact ⟨fun hh ↦ funext hh, fun hh i ↦ congrFun hh i⟩
  have hs' : {q | F q = F p} = S := hs.symm
  let j := Homeomorph.setCongr hs'
  let b := j.symm.transOpenPartialHomeomorph c
  have hpB : (⟨p, fun _ ↦ rfl⟩ : S) ∈ b.source := by
    change j.symm (⟨p, fun _ ↦ rfl⟩ : S) ∈ c.source
    exact hpc
  have hb0 : b (⟨p, fun _ ↦ rfl⟩ : S) = 0 := by
    change c (j.symm (⟨p, fun _ ↦ rfl⟩ : S)) = 0
    exact hc0.trans hm00
  have hb (q : S) (hq : q ∈ b.source) : μ (q : M) X - μ p X = Q (b q).2 := by
    change j.symm q ∈ c.source at hq
    change μ (q : M) X - μ p X = Q (c (j.symm q)).2
    exact hc (j.symm q) hq
  let H : S → ℝ := fun q ↦ μ (q : M) X
  let pS : S := ⟨p,fun _ ↦ rfl⟩
  let P := EuclideanSpace ℝ (Fin (sigPos Q))
  let N' := EuclideanSpace ℝ (Fin (sigNeg Q))
  obtain ⟨F,hF⟩ := signedBlocks Q qNondeg
  let g := (ContinuousLinearEquiv.refl ℝ T).prodCongr F
  let d := b.trans g.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : d.source = b.source := by simp [d]
  have hdp : pS ∈ d.source := by rwa [hsrc]
  have hd0 : d pS = 0 := by
    change g (b pS) = 0
    rw [hb0, map_zero]
  have hD (q : S) (hq : q ∈ d.source) : H q - H pS = signedHeight (d q) := by
    rw [hsrc] at hq
    exact (hb q hq).trans (hF (b q).2)
  refine ⟨Nontrivial P, Nontrivial N', fun W hW hpW ↦ ?_⟩
  obtain ⟨U,r,hr,hU,hpU,hUW,hPC,hI,hsec,hsl⟩ :=
    signedChart_exists_open_section_and_slices d pS hdp hd0 H hD (evenBlockZeroOrLarge _ qPos)
      (evenBlockZeroOrLarge _ qNeg) (W ∩ d.source) (hW.inter d.open_source) ⟨hpW,hdp⟩
  refine ⟨U,r,hr,hU,hpU,hUW.trans inter_subset_left,hPC,hI,hsec,hsl,?_⟩
  intro q hq hzero
  exact signedChart_central_iff_intrinsic d H (H pS) hD (hUW hq).2 hzero

end CannasHarness.Smooth.Ch27CriticalPartialSignedBox
