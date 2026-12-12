import CannasHarness.Chapter28ActualMarkedTimeTransportMask
import CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph
import CannasHarness.Chapter28ActualMarkedOriginalMoserFlow
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedRelativeSymplecticEquivalence
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
open CannasHarness.Chapter28ActualMarkedInvariantMoserField
open CannasHarness.Chapter28ActualMarkedOriginalMoserFlow
open CannasHarness.Chapter28ActualMarkedTimeTransportMask
open CannasHarness.Chapter28ActualMaskedSignedMoserPullback
open CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph

variable {D Y L H : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [CompactSpace L] [T2Space L]
  [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
variable (A : Opens Y)
local notation "M" => (L×A)
local notation "EF" => (D×Y)
local notation "IE" => 𝓘(ℝ,EF)
local instance baseChart : ChartedSpace EF M := prodChartedSpace D L Y A
local instance baseSmooth : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

/-- Actual compact marked orbit-relative symplectic patch: a true
native equivariant diffeomorphism between two open neighborhoods,
fixing the whole marked orbit, with full off-orbit pullback and the
same original marked action. The original tensors must already
agree on the full ambient tangent along the zero orbit. No flow,
inverse, primitive or model-identification witness is supplied. -/
theorem exists_actualMarkedRelativeSymplecticEquivalence
    (R : H→* (Y≃L[ℝ]Y)) (hR : Continuous (fun g : H↦(R g).toContinuousLinearMap))
    (hAInv : ∀ g : H,MapsTo (R g) A A)
    (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (ω₀ ω₁ : SymplecticForm EF M)
    (hMatch : ∀ l : L,ω₁.form (l,z)=ω₀.form (l,z))
    (hInv₀ : ∀ (l : L)(g : H), Form.pullback (E:=EF) (F:=EF)
      (actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g) ω₀.form=ω₀.form)
    (hInv₁ : ∀ (l : L)(g : H), Form.pullback (E:=EF) (F:=EF)
      (actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g) ω₁.form=ω₁.form) :
    ∃ C : PartialDiffeomorph IE IE M M ∞,
      (∀ l : L,(l,z)∈C.source ∧ C (l,z)=(l,z)) ∧
      (∀ (l : L)(g : H),
        let f := actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g
        MapsTo f C.source C.source ∧ MapsTo f C.target C.target ∧
        EqOn (C ∘ f) (f ∘ C) C.source) ∧
      ∀ p∈C.source,Form.pullback (E:=EF) (F:=EF) (C:M→M) ω₁.form p=ω₀.form p := by
  let α := actualMarkedRelativePrimitive A z (ω₁.form-ω₀.form)
  have hData := actualMarkedSignedMoserData A hA z hz ω₀ ω₁ hMatch
  obtain ⟨V,Φ,hV,hΦ,hΦ0,hΦFix,_hVInv,hEqu,hODE,hInj⟩ :=
    exists_actualMarkedOriginalMoserLocalFlow A R hAInv hR hA z hz ω₀ ω₁ hMatch hInv₀ hInv₁
  obtain ⟨χ,B,hχ,hB,hzB,hBInv,hχI,hχ0,hB1⟩ :=
    exists_actualMarkedTimeTransportMask (D:=D) (L:=L) A R hR z hz V hV
  let U : Opens M := ⟨{p | p.2.val∈B},hB.preimage (continuous_subtype_val.comp continuous_snd)⟩
  let f : M→M := fun p↦Φ (p,1)
  have hf : ContMDiff IE IE ∞ f := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have hJ : Icc (0:ℝ) 1⊆Ioo (-1/8:ℝ) (9/8) := by
    intro s hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hUV : (U:Set M)⊆V := fun p hp↦(hB1 p hp).1
  have hUZero (l : L) : (l,z)∈U := by
    change z.val∈B
    rw [hz]
    exact hzB
  have hpull : ∀ p∈U,Form.pullback (E:=EF) (F:=EF) f ω₁.form p=ω₀.form p :=
    actualNativeMaskedSignedMoser_time_one_pullback ω₀ ω₁ α hData.1 hData.2.1 Φ hΦ hΦ0 V
      (fun p hp s hs↦hODE p hp s (hJ hs)) χ hχ hχ0 hχI U U.isOpen (fun p hp↦(hB1 p hp).2)
  have h1 : (1:ℝ)∈Ioo (-1/8:ℝ) (9/8) := hJ ⟨zero_le_one,le_rfl⟩
  obtain ⟨C,hCU,hCim,hCf,hCΩ⟩ :=
    exists_actualNativeSymplecticPartialDiffeomorph ω₀ ω₁ f hf U (1,z) ((hInj 1 h1).mono hUV) hpull
  refine ⟨C,?_,?_,hCΩ⟩
  · intro l
    exact ⟨hCU.symm ▸ hUZero l,(congrFun hCf (l,z)).trans (hΦFix l 1 h1)⟩
  · intro l g
    let a := actualMarkedRhoDiffeomorph (D:=D) A R hAInv z l g
    have hUInv : MapsTo a U U := by
      intro p hp
      change R g p.2.val∈B
      exact (hBInv g p.2.val).2 hp
    have hEq : ∀ p : M,f (a p)=a (f p) := fun p↦hEqu l g p 1
    refine ⟨?_,?_,?_⟩
    · rw [hCU]
      exact hUInv
    · rw [hCim]
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨a p,hUInv hp,hEq p⟩
    · intro p _hp
      change (C:M→M) (a p)=a ((C:M→M) p)
      rw [hCf]
      exact hEq p

end CannasHarness.Chapter28ActualMarkedRelativeSymplecticEquivalence
