import CannasHarness.Chapter30ActualOriginalRegularLinearOrbitModel

/-! Raw tests expose the literal representatives under the exact
chart and its inverse, and verify the actual original slice form
on the true derivative representation at the center. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart.Raw
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralAmbientIsotropy Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLevelIsotropyLinearization

section Chart
variable {H E L Y : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L] [ContinuousConstSMul H L]
  [TopologicalSpace Y]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_exact_linear_target_orbit_model_with_both_literal_representatives
    (χ : Y≃ₜActualNativeOrbitQuotient H L) (x : L) (C : ActualSeparatedIsotropyLinearization H E x)
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u)) :
    let K := MulAction.stabilizer H x
    let T := actualIsotropyLinearTarget C
    letI := actualIsotropyLinearTargetAction C hs
    let a : L→Y := fun u=>χ.symm (actualNativeOrbitClass (G:=H) u)
    ∃ O : Opens Y,(O:Set Y)=Set.range (fun u : C.neighborhood.carrier=>a u.val) ∧ a x∈O ∧
      ∃ e : O≃ₜActualNativeOrbitQuotient K T,
        (∀ (u : C.neighborhood.carrier) (z : O),z.val=a u.val →
          e z=actualNativeOrbitClass (G:=K) (⟨C.chart u.val,
            C.chart.map_source (C.source_eq.symm ▸ u.property)⟩ : T)) ∧
        ∀ v : T,(e.symm (actualNativeOrbitClass (G:=K) v)).val=a (C.chart.symm v.val) := by
  let K := MulAction.stabilizer H x
  let T := actualIsotropyLinearTarget C
  letI := actualIsotropyLinearTargetAction C hs
  let a : L→Y := fun u=>χ.symm (actualNativeOrbitClass (G:=H) u)
  obtain ⟨O,hO,hx,e,hFor,hBack⟩ := actual_isotropy_chart_model_to_original_patch C hs χ
  refine ⟨O,hO,hx,e,?_,?_⟩
  · intro u z h
    exact (hFor u z h).trans (congrArg (actualNativeOrbitClass (G:=K) : T→_) 
      (Subtype.ext (actual_isotropy_chart_homeomorph_val C u)))
  · intro v
    exact (hBack v).trans (congrArg a (actual_isotropy_chart_homeomorph_symm_val C v))

#print axioms raw_exact_linear_target_orbit_model_with_both_literal_representatives
end Chart

section ActualTensor
variable {G D E K X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace X]
local notation "IK" => 𝓘(ℝ,K)

theorem raw_pointwise_actual_signed_beta_preserved_by_the_actual_linear_action
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) (η : Form E M 2)
    (hM : ActualOriginalLiteralLevelOneChartLinearModel (K:=K) ψ μ O s H q c η) :
    let m := μ∘s
    let L := ActualNativeFixedLevel m c
    ∃ (hm : ∀ (a : H) x,m (a•x)=m x) (A : ChartedSpace K L),
      letI := A
      letI := actualNativeFixedLevelMulAction m c hm
      ∃ hA : IsManifold IK ∞ L,
        letI := hA
        ∃ β : SymplecticForm K L,
          β.form=Form.pullback (E:=K) (s∘(Subtype.val : L→X)) η ∧
          ∃ hs : ∀ a : H,ContMDiff IK IK ∞ (fun u : L=>a•u),
            ∀ x : L,
              letI := actualNativeIsotropyJetAction x (fun a=>hs a.val)
              ∀ (a : MulAction.stabilizer H x) (u v : K),
                Form.eval₂ β.form x (a•u) (a•v)=Form.eval₂ β.form x u v := by
  obtain ⟨_,_,_,hm,A,hA,β,hβ,hs,hX⟩ := hM
  letI := A
  letI := hA
  letI := actualNativeFixedLevelMulAction (μ∘s) c hm
  refine ⟨hm,A,hA,β,hβ,hs,fun x=>?_⟩
  letI := actualNativeIsotropyJetAction x (fun a=>hs a.val)
  obtain ⟨_,ht,_⟩ := hX x
  intro a u v
  let J := actualStabilizerNativeJet (E:=K) x a
  have h := DFunLike.congr_fun (ht a) ![u,v]
  change β.form x (J∘ ![u,v])=β.form x ![u,v] at h
  have hv : (J∘ ![u,v])=![J u,J v] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

#print axioms raw_pointwise_actual_signed_beta_preserved_by_the_actual_linear_action
end ActualTensor

section Original
variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem raw_original_regular_same_window_linear_orbit_model_and_beta_jet
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    ∃ A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=ES) p,
      letI := actualBookRegularSliceAction ψ p A
      ∃ (V : Opens A.slice) (hV : ∀ (a : ψ.stabilizer p) x,a•x∈V ↔ x∈V),
        letI := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
        ∃ (W : Opens V) (hW : ∀ (a : ψ.stabilizer p) (x : V),a•x∈W ↔ x∈W),
          ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)),
            letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
            letI := actualRestrictedSliceAction (ψ.stabilizer p) (W:Set V) hW
            let O : Opens M := ⟨_,hO⟩
            let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
            let s : W→M := fun x=>A.inclusion x.val.val
            ψ.orbit p⊆(O:Set M) ∧
            (letI := actualFiniteSliceDeckAction (ψ.stabilizer p) (W:Set V) hW
             IsQuotientCoveringMap Q (ψ.stabilizer p)) ∧
            IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IS ∞ Q ∧
            ∀ c : TD,ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelOneChartLinearModel (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form :=
  exists_actual_original_regular_literal_level_linear_orbit_model (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_original_regular_same_window_linear_orbit_model_and_beta_jet
end Original
end CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart.Raw
