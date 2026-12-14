import CannasHarness.Chapter30ActualFixedOrbitTensorDescent
import CannasHarness.Chapter30ActualTransportedOriginalPrincipalGerm

/-! On the original transported individual level we construct,
rather than supply, the reduced pointwise two-tensor on its actual
orbit quotient. The original moment sign, domain and atlases are
unchanged. There is no claim about a smooth closed field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "p" => (bookBandOrbitClass G : Lt → Qt)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualTransportedDescentBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Actual quotient tensor from the original ambient tensor and the
genuine transported sections. The target form is not part of the
input. -/
def bookActualTransportedReducedTwoTensor (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) : BookNativeTwoForm H Qt := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  exact bookActualFixedOrbitReducedTwoTensor (book_actual_transported_fixed_orbit_projection t P A₀)
    (bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω)

section Native
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]
local notation "IV" => 𝓘(ℝ,V)

/-- On the actual native transported quotient, the vertical
derivative kernel is the radical of the original restricted
tensor. Both identifications use the same original marked jet. -/
theorem book_actual_transported_restriction_radical_eq_ker_class
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (y : Lt)
    (hΩ : ∀ v : E, (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k)
    (u : F) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    (∀ w : F, bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω y ![u,w] = 0) ↔
      mfderiv IF IH p y u = 0 := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let X := bookActualTransportedMarkedOrbitJet (F:=F) t P m y
  have hy : ContMDiffAt IV IE ∞ (fun a : G => a • y.val) (1:G) :=
    (hAct ((1:G),y.val)).comp (1:G) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hRad := (book_actual_transported_restricted_radical t P m Ω hμ hF hB y hy hΩ hHam u).2
  obtain ⟨_,_,hK⟩ := book_actual_transported_original_principal_germ t P m Ω A₀ hFree₀
    hμ hF hB hAct y hΩ hHam
  change (mfderiv IF IH p y).ker = X.range at hK
  change (∀ w : F, bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω y ![u,w] = 0) ↔
    u ∈ (mfderiv IF IH p y).ker
  rw [hK]
  exact hRad

/-- On the exact original individual native orbit quotient the
signed ambient Hamiltonian equation forces the constructed
reduced tensor to pull back to the original restriction, to be
pointwise nondegenerate, and to be unique on this same atlas.
No target tensor, closedness or volume is supplied or concluded. -/
theorem book_actual_transported_reduced_two_tensor
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hΩg : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lt) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lt) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let Ωt := bookActualTransportedReducedTwoTensor t P Ω A₀
    let β := bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω
    bookNativeTwoPullback (E:=F) (F:=H) p Ωt = β ∧
      (∀ (b : Qt) (u : H), (∀ w : H, Ωt b ![u,w] = 0) → u = 0) ∧
      ∀ γ : BookNativeTwoForm H Qt, bookNativeTwoPullback (E:=F) (F:=H) p γ = β → γ = Ωt := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let B := book_actual_transported_fixed_orbit_projection t P A₀
  let β := bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω
  have hActL : ContMDiff ((IV).prod IF) IF ∞ (fun z : G×Lt => z.1 • z.2) :=
    book_actual_transported_level_action_smooth t P hμ.continuous hF hB hAct
  have hT (g : G) : ContMDiff IF IF ∞ (fun y : Lt => g • y) :=
    hActL.comp (contMDiff_const.prodMk contMDiff_id)
  have hU (g : G) : ContMDiff IE IE ∞ (fun y : M => g • y) :=
    hAct.comp (contMDiff_const.prodMk contMDiff_id)
  have hβ (g : G) : bookNativeTwoPullback (E:=F) (F:=F) (fun y : Lt => g • y) β = β :=
    book_actual_transported_restricted_translation_invariant t P Ω hμ.continuous hF hB g (hU g) (hΩg g)
  have hR (y : Lt) (u : F) : (∀ w : F, β y ![u,w] = 0) ↔ mfderiv IF IH p y u = 0 :=
    book_actual_transported_restriction_radical_eq_ker_class t P m Ω A₀ hFree₀ hμ hF hB hAct
      y (hΩ y) (hHam y) u
  exact ⟨book_actual_fixed_orbit_reduced_two_pullback B β hT hβ hR,
    book_actual_fixed_orbit_reduced_two_nondegenerate B β hT hβ hR,
    book_actual_fixed_orbit_reduced_two_unique B β hT hβ hR⟩

end Native
end Cannas.ActualBookNearbyFree
