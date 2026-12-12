import CannasHarness.Chapter30ActualSameWindowLabelGermKernel
import CannasHarness.Chapter30ActualOriginalLiteralLevelTripleOverlap
import CannasHarness.Chapter30ActualLiteralLevelAmbientIsotropy

/-! The actual two label cosets, their literal ambient conjugacy,
and the exact germ criterion on the same original literal level.
These are about the actual smaller isotropy, not a faithful
substitute or an imposed effectiveness condition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4150000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30ActualLevelIsotropyLinearization Ch30ActualLiteralAmbientIsotropy

variable {G D E K X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [TopologicalSpace X]
local notation "IK" => 𝓘(ℝ,K)

def ActualOriginalLiteralLevelSameWindowLabelAmbiguity
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) : Prop :=
  ∃ (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O)
    (hF : (μ∘(Subtype.val : O→M))∘q=(μ∘s)∘(Prod.snd : G×X→X)),
    letI := actualOriginalPhaseImageAction ψ O hO
    let ν := μ∘(Subtype.val : O→M)
    let m := μ∘s
    let L := ActualNativeFixedLevel m c
    ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (a : H) x,m (a•x)=m x)
      (A : ChartedSpace K L),
      letI := A
      letI := actualNativeFixedLevelMulAction ν c hν
      letI := actualNativeFixedLevelMulAction m c hm
      let r := actualPhaseMomentLevelProjection q ν m hF c
      ∃ hA : IsManifold IK ∞ L,
        letI := hA
        (∀ x : L,Nonempty (ActualSeparatedIsotropyLinearization H K x)) ∧
        ∀ (u v : L) (h : H),h•u=v →
          (setOf (fun k : H=>k•u=v))=(fun a : H=>h*a) '' (MulAction.stabilizer H u : Set H) ∧
          (setOf (fun k : H=>k•u=v))=(fun a : H=>a*h) '' (MulAction.stabilizer H v : Set H) ∧
          ψ.stabilizer ((r (1,v)).val.val)=
            (ψ.stabilizer ((r (1,u)).val.val)).map (MulAut.conj (h:G)).toMonoidHom ∧
          ∀ (x₁ x₂ : L) (C₁ : ActualSeparatedIsotropyLinearization H K x₁)
            (C₂ : ActualSeparatedIsotropyLinearization H K x₂) (k : H),
              u∈C₁.neighborhood.carrier → v∈C₂.neighborhood.carrier → k•u=v →
              ActualSameWindowLabelAmbiguityAt C₁ C₂ h k u v

theorem actual_original_literal_level_same_window_label_ambiguity [T2Space X]
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [Finite H] [MulAction H X]
    (q : G×X→O) (c : V) (η : Form E M 2)
    (hIso : ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s H q c)
    (hLevel : ActualNativeLevelSlicePreservingForm (H:=H) (K:=K) (μ∘s) c s η) :
    ActualOriginalLiteralLevelSameWindowLabelAmbiguity (K:=K) ψ μ O s H q c := by
  obtain ⟨hO,hF,hν,hm₀,hAmb⟩ := hIso
  obtain ⟨hm,A,hA,_,_,hT⟩ := hLevel
  letI := actualOriginalPhaseImageAction ψ O hO
  let ν := μ∘(Subtype.val : O→M)
  let m := μ∘s
  let L := ActualNativeFixedLevel m c
  letI := A
  letI := hA
  letI := actualNativeFixedLevelMulAction ν c hν
  letI := actualNativeFixedLevelMulAction m c hm
  have hs (a : H) : ContMDiff IK IK ∞ (fun u : L=>a•u) := by
    obtain ⟨T,he,_⟩ := hT a
    exact he ▸ T.contMDiff
  letI : ContinuousConstSMul H L := ⟨fun a=>(hs a).continuous⟩
  refine ⟨hO,hF,hν,hm,A,hA,fun x=>exists_actual_separated_isotropy_linearization x (fun a=>hs a.val),?_⟩
  intro u v h hh
  refine ⟨actual_overlap_labels_are_source_coset hh,actual_overlap_labels_are_target_coset hh,?_,?_⟩
  · exact (hAmb v).2.trans ((actual_overlap_embedded_point_stabilizer_conjugate H hh).trans
      (congrArg (fun B : Subgroup G=>B.map (MulAut.conj (h:G)).toMonoidHom) (hAmb u).2.symm))
  · intro x₁ x₂ C₁ C₂ k hu hv hk
    obtain ⟨T,hEq,_⟩ := hT h
    obtain ⟨S,hEq',_⟩ := hT k
    exact actual_same_window_label_ambiguity_at C₁ C₂ h k u v hu hv hh hk T S hEq hEq'

#print axioms actual_original_literal_level_same_window_label_ambiguity
end CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
