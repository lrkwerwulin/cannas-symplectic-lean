import CannasHarness.Chapter30ActualMarkedHomBundle

/-! The original common form restriction gives the exact
coordinate mixed equations in the genuine three charts.
Construct a smooth native Hom section on a neighborhood of
each marked point, using both proved local splits. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Bundle Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles
open CannasHarness.Smooth.Ch30ActualFixedFibreJet

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,W) ∞ Z] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IL" => 𝓘(ℝ,E→L[ℝ]F)
local notation "idZ" => actualMarkedBaseIdentity W Z

/-- The marked common derivative evaluated after the actual
forward common frame, in the original ambient forward frame. -/
theorem actual_markedEmbeddingChartJet_forward_eval
    (i : C^∞⟮IZ,Z;IM,M⟯) (q : Z) (p : M) (z : Z)
    (hZ : z ∈ (actualMarkedAmbientFrame idZ q).baseSet) (w : W) :
    actualMarkedEmbeddingChartJet i q p z ((actualMarkedAmbientFrame idZ q).continuousLinearMapAt ℝ z w) =
      (actualMarkedAmbientFrame i p).continuousLinearMapAt ℝ z (actualMarkedEmbeddingJet i z w) := by
  let s := actualMarkedAmbientFrame idZ q
  let e := actualMarkedAmbientFrame i p
  have h : (show W from s.symmL ℝ z (s.continuousLinearMapAt ℝ z w)) = w :=
    s.symmL_continuousLinearMapAt hZ w
  exact congrArg (fun u : W ↦ e.continuousLinearMapAt ℝ z (actualMarkedEmbeddingJet i z u)) h

/-- The original equality of pullbacks compared in the three
true coordinate frames, at the same true base point. -/
theorem actual_markedEmbeddingChartJets_commonForm
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (om₀ : Form E M 2) (om₁ : Form F N 2)
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ om₀ = Form.pullback (E:=W) (F:=F) i₁ om₁)
    (q : Z) (p₀ : M) (p₁ : N) (z : Z)
    (h₀ : z ∈ (actualMarkedAmbientFrame i₀ p₀).baseSet)
    (h₁ : z ∈ (actualMarkedAmbientFrame i₁ p₁).baseSet) (u v : W) :
    actualMarkedChartFlat om₁ i₁ p₁ z (actualMarkedEmbeddingChartJet i₁ q p₁ z u)
      (actualMarkedEmbeddingChartJet i₁ q p₁ z v) =
    actualMarkedChartFlat om₀ i₀ p₀ z (actualMarkedEmbeddingChartJet i₀ q p₀ z u)
      (actualMarkedEmbeddingChartJet i₀ q p₀ z v) := by
  let s := actualMarkedAmbientFrame idZ q
  let U : W := s.symmL ℝ z u
  let V : W := s.symmL ℝ z v
  have hpb := congrArg (fun om : Form W Z 2 ↦ Form.eval₂ om z U V) hCommon.symm
  have hce₀ := (actual_markedChartFlat_eval om₀ i₀ p₀ z h₀ _ _).trans
    (congrArg₂ (Form.eval₂ om₀ (i₀ z)) (actual_markedEmbeddingChartJet_inverse_eval i₀ q p₀ z h₀ u)
      (actual_markedEmbeddingChartJet_inverse_eval i₀ q p₀ z h₀ v))
  have hce₁ := (actual_markedChartFlat_eval om₁ i₁ p₁ z h₁ _ _).trans
    (congrArg₂ (Form.eval₂ om₁ (i₁ z)) (actual_markedEmbeddingChartJet_inverse_eval i₁ q p₁ z h₁ u)
      (actual_markedEmbeddingChartJet_inverse_eval i₁ q p₁ z h₁ v))
  exact hce₁.trans ((actual_original_pullbackFibre_eval i₁ om₁ z U V).symm.trans
    (hpb.trans ((actual_original_pullbackFibre_eval i₀ om₀ z U V).trans hce₀.symm)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Move back the two proved coordinate equations to the actual
same-base native Hom fibre. -/
theorem actual_markedNativeChartBack_mixed
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (C : Z→E→L[ℝ]F) (q : Z) (p₀ : M) (p₁ : N) (z : Z)
    (hZ : z ∈ (actualMarkedAmbientFrame idZ q).baseSet)
    (h₀ : z ∈ (actualMarkedAmbientFrame i₀ p₀).baseSet) (h₁ : z ∈ (actualMarkedAmbientFrame i₁ p₁).baseSet)
    (hMark : ∀ w, C z (actualMarkedEmbeddingChartJet i₀ q p₀ z w) = actualMarkedEmbeddingChartJet i₁ q p₁ z w)
    (hCross : ∀ v w,
      actualMarkedChartFlat ω₁.form i₁ p₁ z (C z v) (actualMarkedEmbeddingChartJet i₁ q p₁ z w) =
        actualMarkedChartFlat ω₀.form i₀ p₀ z v (actualMarkedEmbeddingChartJet i₀ q p₀ z w)) :
    ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z (show E→L[ℝ]F from actualMarkedNativeChartBack (E:=E) (F:=F) i₀ i₁ C p₀ p₁ z) := by
  let s := actualMarkedAmbientFrame idZ q
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  let K := actualMarkedNativeChartBack i₀ i₁ C p₀ p₁ z
  have hReturn₀ (w : W) :
      e₀.symmL ℝ z (actualMarkedEmbeddingChartJet i₀ q p₀ z (s.continuousLinearMapAt ℝ z w)) =
        actualMarkedEmbeddingJet i₀ z w := (actual_markedEmbeddingChartJet_inverse_eval i₀ q p₀ z h₀ _).trans
    (congrArg (actualMarkedEmbeddingJet i₀ z) (s.symmL_continuousLinearMapAt hZ w))
  have hReturn₁ (w : W) :
      e₁.symmL ℝ z (actualMarkedEmbeddingChartJet i₁ q p₁ z (s.continuousLinearMapAt ℝ z w)) =
        actualMarkedEmbeddingJet i₁ z w := (actual_markedEmbeddingChartJet_inverse_eval i₁ q p₁ z h₁ _).trans
    (congrArg (actualMarkedEmbeddingJet i₁ z) (s.symmL_continuousLinearMapAt hZ w))
  refine ⟨?_,?_⟩
  · intro w
    let u : W := s.continuousLinearMapAt ℝ z w
    change e₁.symmL ℝ z (C z (e₀.continuousLinearMapAt ℝ z (actualMarkedEmbeddingJet i₀ z w))) =
      actualMarkedEmbeddingJet i₁ z w
    calc
      _ = e₁.symmL ℝ z (C z (actualMarkedEmbeddingChartJet i₀ q p₀ z u)) :=
        congrArg (fun x : E ↦ e₁.symmL ℝ z (C z x))
          (actual_markedEmbeddingChartJet_forward_eval i₀ q p₀ z hZ w).symm
      _ = e₁.symmL ℝ z (actualMarkedEmbeddingChartJet i₁ q p₁ z u) :=
        congrArg (e₁.symmL ℝ z) (hMark u)
      _ = _ := hReturn₁ w
  · intro v w
    let y : E := e₀.continuousLinearMapAt ℝ z v
    let u : W := s.continuousLinearMapAt ℝ z w
    have hLeft : actualMarkedChartFlat ω₁.form i₁ p₁ z (C z y) (actualMarkedEmbeddingChartJet i₁ q p₁ z u) =
        Form.eval₂ ω₁.form (i₁ z) (K v) (actualMarkedEmbeddingJet i₁ z w) :=
      (actual_markedChartFlat_eval ω₁.form i₁ p₁ z h₁ _ _).trans
        (congrArg (Form.eval₂ ω₁.form (i₁ z) (K v)) (hReturn₁ w))
    have hRight : actualMarkedChartFlat ω₀.form i₀ p₀ z y (actualMarkedEmbeddingChartJet i₀ q p₀ z u) =
        Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w) :=
      (actual_markedChartFlat_eval ω₀.form i₀ p₀ z h₀ _ _).trans
        (congrArg₂ (Form.eval₂ ω₀.form (i₀ z)) (e₀.symmL_continuousLinearMapAt h₀ v) (hReturn₀ w))
    exact hLeft.symm.trans ((hCross y u).trans hRight)

variable [FiniteDimensional ℝ W]

/-- A genuine local section satisfying both exact constraints
near every marked point. Only the original intrinsic embedding
jets and form equality are inputs. No smooth selecting map. -/
theorem exists_actual_original_local_mixedSection
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form)
    (z₀ : Z) (hi₀ : Injective (actualMarkedEmbeddingJet i₀ z₀)) (hi₁ : Injective (actualMarkedEmbeddingJet i₁ z₀)) :
    ∃ U : Set Z, IsOpen U ∧ z₀ ∈ U ∧ ∃ L : Z→E→L[ℝ]F,
      ContMDiffOn IZ ((IZ).prod IL) ∞ (actualMarkedHomSection i₀ i₁ L) U ∧
      ∀ z ∈ U, ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z (L z) := by
  let q := z₀
  let p₀ := i₀ z₀
  let p₁ := i₁ z₀
  let e := actualMarkedAmbientFrame idZ q
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  have hz : z₀ ∈ e.baseSet := (actual_markedAmbientFrame_mem_iff idZ q z₀).2 (mem_chart_source W q)
  have h₀ : z₀ ∈ e₀.baseSet := (actual_markedAmbientFrame_mem_iff i₀ p₀ z₀).2 (mem_chart_source E p₀)
  have h₁ : z₀ ∈ e₁.baseSet := (actual_markedAmbientFrame_mem_iff i₁ p₁ z₀).2 (mem_chart_source F p₁)
  obtain ⟨V₀,hV₀,hz₀,hI₀,Q₀,hQ₀,hS₀,_,_⟩ := exists_actual_markedEmbeddingChart_localSplit i₀ q p₀ z₀ hz h₀ hi₀
  obtain ⟨V₁,hV₁,hz₁,hI₁,Q₁,hQ₁,hS₁,_,_⟩ := exists_actual_markedEmbeddingChart_localSplit i₁ q p₁ z₀ hz h₁ hi₁
  let U := V₀ ∩ V₁
  let J₀ := actualMarkedEmbeddingChartJet i₀ q p₀
  let J₁ := actualMarkedEmbeddingChartJet i₁ q p₁
  let A := actualMarkedChartFlat ω₀.form i₀ p₀
  let B := actualMarkedChartFlat ω₁.form i₁ p₁
  let C := fun z : Z ↦ actualLocalCrossSolution (A z) (B z) (J₀ z) (J₁ z) (Q₀ z) (Q₁ z)
  have hU₀ : U ⊆ e.baseSet ∩ e₀.baseSet := fun _ h ↦ hI₀ h.1
  have hU₁ : U ⊆ e.baseSet ∩ e₁.baseSet := fun _ h ↦ hI₁ h.2
  have hh₀ : U ⊆ e₀.baseSet := fun _ h ↦ (hU₀ h).2
  have hh₁ : U ⊆ e₁.baseSet := fun _ h ↦ (hU₁ h).2
  have hB z (h : z ∈ U) : (B z).IsInvertible :=
    actual_markedChartFlat_isInvertible ω₁.form ω₁.isSymplectic.2.2 i₁ p₁ z (hh₁ h)
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hC : ContMDiffOn IZ IL ∞ C U :=
    actual_localCrossSolution_contMDiffOn A B J₀ J₁ Q₀ Q₁ U
      ((actual_markedChartFlat_contMDiffOn ω₀.form ω₀.isSymplectic.1 i₀ p₀).mono hh₀)
      ((actual_markedChartFlat_contMDiffOn ω₁.form ω₁.isSymplectic.1 i₁ p₁).mono hh₁) hB
      ((actual_markedEmbeddingChartJet_contMDiffOn i₀ q p₀).mono hU₀)
      ((actual_markedEmbeddingChartJet_contMDiffOn i₁ q p₁).mono hU₁)
      (hQ₀.mono inter_subset_left) (hQ₁.mono inter_subset_right)
  refine ⟨U,hV₀.inter hV₁,⟨hz₀,hz₁⟩,actualMarkedNativeChartBack i₀ i₁ C p₀ p₁,
    actual_markedNativeChartBack_hom_contMDiffOn i₀ i₁ C p₀ p₁ U (fun _ h ↦ ⟨hh₀ h,hh₁ h⟩) hC,?_⟩
  intro z h
  have hS0 (u : W) : Q₀ z (J₀ z u) = u := DFunLike.congr_fun (hS₀ z h.1) u
  have hS1 (u : W) : Q₁ z (J₁ z u) = u := DFunLike.congr_fun (hS₁ z h.2) u
  obtain ⟨hMark,hCross⟩ := actual_localCrossSolution_spec (A z) (B z) (J₀ z) (J₁ z)
    (Q₀ z) (Q₁ z) hS0 hS1 (hB z h)
    (actual_markedEmbeddingChartJets_commonForm i₀ i₁ ω₀.form ω₁.form hCommon q p₀ p₁ z (hh₀ h) (hh₁ h))
  exact actual_markedNativeChartBack_mixed i₀ i₁ ω₀ ω₁ C q p₀ p₁ z (hU₀ h).1 (hh₀ h) (hh₁ h) hMark hCross

#print axioms actual_markedEmbeddingChartJet_forward_eval
#print axioms actual_markedEmbeddingChartJets_commonForm
#print axioms actual_markedNativeChartBack_mixed
#print axioms exists_actual_original_local_mixedSection
end CannasHarness.Smooth.Ch30ActualMarkedBundles
