import CannasHarness.Chapter30ActualPhysicalMomentClockJet

/-! At each genuine point of the supplied physical band, the same
physical derivative has a two-sided continuous-linear inverse. This
uses only the local germ of the true inverse, whose clock has just
been identified with the original moment. No new band is produced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)
  [ChartedSpace F ↥(bookMomentLevelAction μ hInv c)]
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F×Y)
local notation "N" => (BookActualPhysicalBandDomain μ hInv c r)
local instance bookActualInverseTangentProductChart : ChartedSpace (F × BookActualClockCoordinates ι)
    (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (↥(bookMomentLevelAction μ hInv c))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Chain rule on the actual two inverse germs. The first of the
two identities uses the exact inverse on the physical band; the
other uses only its agreement with the identity in that open
ambient neighborhood. No differentiation of the arbitrary extension
outside the band is used. -/
theorem book_actual_physical_band_tangent_inverse
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1)) (q : N) :
    let D : F×Y →L[ℝ] E := mfderiv IN IE (bookActualPhysicalBandAmbient P) q
    ∃ B : E →L[ℝ] F×Y, B.comp D = ContinuousLinearMap.id ℝ (F×Y) ∧
      D.comp B = ContinuousLinearMap.id ℝ E := by
  classical
  let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
  let f : N → M := bookActualPhysicalBandAmbient P
  let s : U → N := fun b => P.physical.symm b
  let g : M → N := fun x => if hx : x ∈ U then s ⟨x,hx⟩ else q
  let b : U := P.physical q
  let C := bookActualClockOpens Y r
  let clk : U → C := fun x => (P.physical.symm x).2
  have hclk : ContMDiff (M':=C) IE IY ∞ clk := book_actual_band_inverse_clock_smooth P hμ
  have hS : ContMDiff IE IN ∞ s := by
    rw [modelWithCornersSelf_prod]
    exact ContMDiff.prodMk (N':=C) hB hclk
  have hG : ∀ z : U, g z.val = s z := fun z => dif_pos z.property
  have hgs : ContMDiffAt IE IN ∞ (fun z : U => g z.val) b := by
    rw [funext hG]
    exact hS b
  have hg : ContMDiffAt IE IN ∞ g (f q) := contMDiffAt_subtype_iff.mp hgs
  have hGF : g ∘ f = id := by
    funext p
    exact (hG (P.physical p)).trans (P.physical.symm_apply_apply p)
  have hFg : f ∘ g =ᶠ[𝓝 (f q)] id := by
    have hIn : f q ∈ U := b.property
    filter_upwards [U.isOpen.mem_nhds hIn] with x hx
    let u : U := ⟨x,hx⟩
    change f (g u.val) = u.val
    rw [hG u]
    exact congrArg (fun z : U => z.val) (P.physical.apply_symm_apply u)
  have hGq : g (f q) = q := congrFun hGF q
  have hd₁ := mfderiv_comp (I:=IN) (I':=IE) (I'':=IN) q
    (hg.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  have hd₂ : (mfderiv IE IE (f ∘ g) (f q) : E →L[ℝ] E) =
      (mfderiv IN IE f q : F×Y →L[ℝ] E).comp (mfderiv IE IN g (f q)) := by
    have h := mfderiv_comp (I:=IE) (I':=IN) (I'':=IE) (f:=g) (g:=f) (f q)
      (hF.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    rw [hGq] at h
    exact h
  refine ⟨mfderiv IE IN g (f q),hd₁.symm.trans ?_,hd₂.symm.trans ?_⟩
  · rw [hGF,mfderiv_id]
    rfl
  · exact (hFg.mfderiv_eq (I:=IE) (I':=IE)).trans mfderiv_id

end Cannas.ActualBookNearbyFree
