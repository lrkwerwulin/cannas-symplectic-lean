import CannasHarness.Chapter30ActualOriginalRegularIsotropyNeighborhoods

/-! Raw checks of actual center membership, finite separation,
explicit representative formulas on the original local quotient,
and the original regular input with no supplied chart or escape
to a different stabilizer group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy.Raw
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualNativeOrbitWindow

section Finite
variable {H X : Type*} [Group H] [Finite H] [TopologicalSpace X] [T2Space X] [MulAction H X]
  [ContinuousConstSMul H X]
theorem raw_actual_stabilizer_open_invariant_and_separated (x : X) (B : Opens X) (hx : x∈B) :
    ∃ U : Opens X,x∈U ∧ (U:Set X)⊆(B:Set X) ∧
      (∀ (a : MulAction.stabilizer H x) (y : X),a.val•y∈U ↔ y∈U) ∧
      ∀ a : H,a∉MulAction.stabilizer H x → Disjoint ((fun y : X=>a•y) '' (U:Set X)) (U:Set X) := by
  obtain ⟨U,h⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H) x B hx
  exact ⟨U.carrier,U.center_mem,h,U.invariant,U.disjoint_translate⟩
#print axioms raw_actual_stabilizer_open_invariant_and_separated
end Finite

section ActualPhase
variable {G X Z V : Type*} [Group G] [MulAction G Z]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]

omit [TopologicalSpace G] in
theorem raw_actual_level_open_patch_representatives
    (H : Subgroup G) [MulAction H X]
    (q : G×X→Z) (ν : Z→V) (m : X→V) (hFact : ν∘q=m∘(Prod.snd : G×X→X)) (c : V)
    (hData : ActualFinitePhaseLevelIsotropyPatches H q ν m hFact c) :
    ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (h : H) x,m (h•x)=m x),
      letI := actualNativeFixedLevelMulAction ν c hν
      letI := actualNativeFixedLevelMulAction m c hm
      let r := actualPhaseMomentLevelProjection q ν m hFact c
      let Y := ActualNativeOrbitQuotient G (ActualNativeFixedLevel ν c)
      let a : ActualNativeFixedLevel m c→Y := fun x=>actualNativeOrbitClass (G:=G) (r (1,x))
      ∀ x : ActualNativeFixedLevel m c,∃ U : ActualFiniteIsotropyNeighborhood H x,
        let K := MulAction.stabilizer H x
        letI := actualIsotropyNeighborhoodAction U
        ∃ O : Opens Y,(O:Set Y)=Set.range (fun u : U.carrier=>a u.val) ∧ a x∈O ∧
          ∃ E : ActualNativeOrbitQuotient K U.carrier ≃ₜ O,
            (∀ u : U.carrier,(E (actualNativeOrbitClass (G:=K) u)).val=
              actualNativeOrbitClass (G:=G) (r (1,u.val))) ∧
            ∀ (u : U.carrier) (y : O),y.val=actualNativeOrbitClass (G:=G) (r (1,u.val)) →
              E.symm y=actualNativeOrbitClass (G:=K) u := by
  obtain ⟨hν,hm,_,_,_,hAll⟩ := hData
  exact ⟨hν,hm,hAll⟩

#print axioms raw_actual_level_open_patch_representatives
end ActualPhase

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

theorem raw_original_regular_window_actual_isotropy_patches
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
            ∀ c : TD,ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s (ψ.stabilizer p) Q c :=
  exists_actual_original_finite_stabilizer_regular_isotropy_patches (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_original_regular_window_actual_isotropy_patches
end Original
end CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy.Raw
