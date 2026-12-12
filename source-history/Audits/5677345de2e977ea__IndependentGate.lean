import CannasHarness.Chapter30ActualOriginalNativeFiniteLevelOrbitQuotient

/-! Raw checks show that the restriction is the literal map on the
two inherited levels, check both representative formulas under the
actual group actions, and invoke the original finite-window theorem
without a supplied chart, quotient, or fiber criterion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3550000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient.Raw
open Ch30ActualCoverLiouville Ch30ActualSliceLevelAtlas Ch30FiniteStabilizerChart
open Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow Ch30ActualFiniteLevelSliceAction

section Cover
variable {G X Z V : Type*} [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]

theorem raw_literal_level_open_cover
    (q : G×X→Z) (ν : Z→V) (m : X→V)
    (hF : ν∘q=m∘(Prod.snd : G×X→X)) (c : V)
    (hq : IsCoveringMap q) (hs : Surjective q) :
    ∃ r : G×{x : X // m x=c}→{z : Z // ν z=c},
      (∀ (g : G) (x : {x : X // m x=c}),(r (g,x)).val=q (g,x.val)) ∧
      IsCoveringMap r ∧ IsOpenQuotientMap r :=
  ⟨actualPhaseMomentLevelProjection q ν m hF c,fun _ _=>rfl,
    actual_phase_moment_level_projection_isCoveringMap q ν m hF c hq,
    actual_phase_moment_level_projection_isOpenQuotientMap q ν m hF c hq hs⟩

#print axioms raw_literal_level_open_cover
end Cover

section Representatives
variable {G D E X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace X]

theorem raw_actual_image_level_orbit_quotient_representatives
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X] (q : G×X→O) (c : V)
    (hData : ActualOriginalFiniteImageLevelOrbitQuotientData ψ μ O s H q c) :
    ∃ (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O)
      (hF : (μ∘(Subtype.val : O→M))∘q=(μ∘s)∘(Prod.snd : G×X→X)),
      letI := actualOriginalPhaseImageAction ψ O hO
      let ν := μ∘(Subtype.val : O→M)
      let m := μ∘s
      ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (a : H) x,m (a•x)=m x),
        letI := actualNativeFixedLevelMulAction ν c hν
        letI := actualNativeFixedLevelMulAction m c hm
        let r := actualPhaseMomentLevelProjection q ν m hF c
        ∃ e : ActualNativeOrbitQuotient G {z : O // ν z=c} ≃ₜ
            ActualNativeOrbitQuotient H {x : X // m x=c},
          (∀ (g : G) (x : {x : X // m x=c}),
            e (actualNativeOrbitClass (G:=G) (r (g,x)))=actualNativeOrbitClass (G:=H) x) ∧
          ∀ x : {x : X // m x=c},
            e.symm (actualNativeOrbitClass (G:=H) x)=actualNativeOrbitClass (G:=G) (r (1,x)) := by
  obtain ⟨hO,hF,hν,hm,_,_,_,e,he,hs⟩ := hData
  exact ⟨hO,hF,hν,hm,e,fun g x=>he (g,x),hs⟩

#print axioms raw_actual_image_level_orbit_quotient_representatives
end Representatives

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

theorem raw_literal_finite_stabilizer_original_image_quotient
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
            ∀ c : TD,ActualOriginalFiniteImageLevelOrbitQuotientData ψ μ O s (ψ.stabilizer p) Q c :=
  exists_actual_original_finite_stabilizer_level_orbit_homeomorph (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_literal_finite_stabilizer_original_image_quotient
end Original
end CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient.Raw
