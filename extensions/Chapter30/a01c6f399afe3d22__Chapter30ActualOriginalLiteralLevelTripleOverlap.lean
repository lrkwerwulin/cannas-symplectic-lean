import CannasHarness.Chapter30ActualSameWindowIsotropyTripleCocycle
import CannasHarness.Chapter30ActualOriginalLiteralLevelWithinWindowOverlap

/-! Apply the triple cocycle to the same true literal level,
the actual finite action on it, and its actual original signed
form and quotient anchor, without assuming any of these lifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30ActualLevelIsotropyLinearization

variable {G D E K X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [TopologicalSpace X]
local notation "IK" => 𝓘(ℝ,K)

def ActualOriginalLiteralLevelWithinWindowTripleOverlap
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) (η : Form E M 2) : Prop :=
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
      let anchor : L→ActualNativeOrbitQuotient G (ActualNativeFixedLevel ν c) :=
        fun u=>actualNativeOrbitClass (G:=G) (r (1,u))
      ∃ hA : IsManifold IK ∞ L,
        letI := hA
        ∃ β : SymplecticForm K L,
          β.form=Form.pullback (E:=K) (s∘(Subtype.val : L→X)) η ∧
          (∀ u v : L,anchor u=anchor v ↔ ∃ h : H,h•u=v) ∧
          (∀ x : L,Nonempty (ActualSeparatedIsotropyLinearization H K x)) ∧
          ∀ (x₁ x₂ x₃ : L) (C₁ : ActualSeparatedIsotropyLinearization H K x₁)
            (C₂ : ActualSeparatedIsotropyLinearization H K x₂)
            (C₃ : ActualSeparatedIsotropyLinearization H K x₃) (h k : H),
            ActualSameWindowIsotropyTripleCocycle C₁ C₂ C₃ h k β.form anchor

theorem actual_original_literal_level_within_window_triple_overlap [T2Space X]
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [Finite H] [MulAction H X]
    (q : G×X→O) (c : V) (η : Form E M 2)
    (hOld : ActualOriginalFiniteImageLevelOrbitQuotientData ψ μ O s H q c)
    (hLevel : ActualNativeLevelSlicePreservingForm (H:=H) (K:=K) (μ∘s) c s η) :
    ActualOriginalLiteralLevelWithinWindowTripleOverlap (K:=K) ψ μ O s H q c η := by
  obtain ⟨hO,hF,hν,hm₀,_,_,_,e,_,hBack⟩ := hOld
  obtain ⟨hm,A,hA,β,hβ,hT⟩ := hLevel
  letI := actualOriginalPhaseImageAction ψ O hO
  let ν := μ∘(Subtype.val : O→M)
  let m := μ∘s
  let L := ActualNativeFixedLevel m c
  letI := A
  letI := hA
  letI := actualNativeFixedLevelMulAction ν c hν
  letI := actualNativeFixedLevelMulAction m c hm
  let r := actualPhaseMomentLevelProjection q ν m hF c
  let anchor : L→ActualNativeOrbitQuotient G (ActualNativeFixedLevel ν c) :=
    fun u=>actualNativeOrbitClass (G:=G) (r (1,u))
  have hOrb (u v : L) : anchor u=anchor v ↔ ∃ h : H,h•u=v := by
    constructor
    · intro ha
      have he : e.symm (actualNativeOrbitClass (G:=H) v)=e.symm (actualNativeOrbitClass (G:=H) u) :=
        (hBack v).trans (ha.symm.trans (hBack u).symm)
      exact (actual_native_orbit_class_eq_iff (G:=H) v u).mp (e.symm.injective he)
    · intro hv
      have he := (actual_native_orbit_class_eq_iff (G:=H) v u).mpr hv
      exact (hBack u).symm.trans ((congrArg e.symm he.symm).trans (hBack v))
  have hs (a : H) : ContMDiff IK IK ∞ (fun u : L=>a•u) := by
    obtain ⟨T,he,_⟩ := hT a
    exact he ▸ T.contMDiff
  letI : ContinuousConstSMul H L := ⟨fun a=>(hs a).continuous⟩
  refine ⟨hO,hF,hν,hm,A,hA,β,hβ,hOrb,
    fun x=>exists_actual_separated_isotropy_linearization x (fun a=>hs a.val),?_⟩
  intro x₁ x₂ x₃ C₁ C₂ C₃ h k
  obtain ⟨T,hT₁,_⟩ := hT h
  obtain ⟨S,hT₂,_⟩ := hT k
  have hP (a : H) : Form.pullback (E:=K) (fun u : L=>a•u) β.form=β.form := by
    obtain ⟨T',hEq',hP'⟩ := hT a
    exact hEq' ▸ hP'
  exact actual_same_window_isotropy_triple_cocycle C₁ C₂ C₃ h k β.form anchor
    T S hT₁ hT₂ hP (fun a u=>((hOrb u (a•u)).mpr ⟨a,rfl⟩).symm)

#print axioms actual_original_literal_level_within_window_triple_overlap
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
