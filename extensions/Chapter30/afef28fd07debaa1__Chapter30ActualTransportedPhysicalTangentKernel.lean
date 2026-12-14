import CannasHarness.Chapter30ActualTransportedPhysicalInclusionSplit
import CannasHarness.Chapter30ActualPhysicalBandInverseTangent

/-! The differential of the literal physical inclusion in its given
transported native structure has range exactly the kernel of the
actual moment differential. This is not an agreement theorem with
some independently supplied native structure on the same subtype. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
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
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F×Y)
local notation "N" => (BookActualPhysicalBandDomain μ hInv c r)
local instance bookActualTransportedTangentKernelProductChart : ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- The actual fixed-level tangent jet followed into the ambient
manifold is the horizontal jet of the same actual band. -/
theorem book_actual_transported_level_horizontal_jet
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) (z : L₀) (v : F) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
    mfderiv IF IE (Subtype.val : Lt → M) (e z) (mfderiv IF IF e z v) =
      mfderiv IN IE (bookActualPhysicalBandAmbient P) (z,t) (v,0) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let i : Lt → M := Subtype.val
  let g : N → M := bookActualPhysicalBandAmbient P
  let j : L₀ → N := fun x => (x,t)
  have hi : ContMDiff IF IE ∞ i := book_actual_transported_level_inclusion_smooth t P hF
  have hj : ContMDiff IF IN ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hJ : mfderiv IF IN j z v = (v,0) := by
    rw [modelWithCornersSelf_prod]
    exact book_native_fixed_clock_product_mfderiv t z v
  have hE : i ∘ e = g ∘ j := rfl
  have hL := mfderiv_comp_apply (I:=IF) (I':=IF) (I'':=IE) z
    (hi.mdifferentiableAt (by simp)) (e.contMDiff.mdifferentiableAt (by simp)) v
  have hR := mfderiv_comp_apply (I:=IF) (I':=IN) (I'':=IE) z
    (hF.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) v
  have hEq := congrArg (fun f : L₀ → M => mfderiv IF IE f z v) hE
  exact hL.symm.trans (hEq.trans (hR.trans (congrArg (mfderiv IN IE g (z,t)) hJ)))

/-- Both halves of the actual native regular-level tangent
identification at every point of the literal transported level.
The normal right split uses the canonical physical-clock jet. -/
theorem book_actual_transported_level_tangent_kernel
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1)) (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
    let A : F →L[ℝ] E := mfderiv IF IE (Subtype.val : Lt → M) y
    let D : E →L[ℝ] Y := mfderiv IE IY μ y.val
    Injective A ∧ A.range = D.ker ∧
      D.comp (bookActualPhysicalClockTangentLift (E:=E) (F:=F) P (e.symm y,t)) = ContinuousLinearMap.id ℝ Y := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let z := e.symm y
  let q : N := (z,t)
  let i : Lt → M := Subtype.val
  let g : N → M := bookActualPhysicalBandAmbient P
  let A : F →L[ℝ] E := mfderiv IF IE i y
  let D : E →L[ℝ] Y := mfderiv IE IY μ y.val
  let J : F×Y →L[ℝ] E := mfderiv IN IE g q
  have hy : e z = y := e.apply_symm_apply y
  have hx : g q = i y := congrArg i hy
  have hLeft := book_actual_transported_level_inclusion_left_split t P hμ.continuous hF hB y
  obtain ⟨A',hA'⟩ := hLeft
  have hA : Injective A := by
    intro u v huv
    have hu : A' (A u) = u := DFunLike.congr_fun hA' u
    have hv : A' (A v) = v := DFunLike.congr_fun hA' v
    exact hu.symm.trans ((congrArg A' huv).trans hv)
  change Injective A ∧ A.range = D.ker ∧
    D.comp (bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q) = ContinuousLinearMap.id ℝ Y
  refine ⟨hA,?_,?_⟩
  · have hclk : D.comp J = ContinuousLinearMap.snd ℝ F Y := by
      have h := book_actual_physical_moment_clock_jet (F:=F) P hμ hF q
      change (mfderiv IE IY μ (g q) : E →L[ℝ] Y).comp J = ContinuousLinearMap.snd ℝ F Y at h
      rw [hx] at h
      exact h
    obtain ⟨B,_,hJ⟩ := book_actual_physical_band_tangent_inverse P hμ hF hB q
    have hH (v : F) : A (mfderiv IF IF e z v) = J (v,0) := by
      have h := book_actual_transported_level_horizontal_jet t P hF z v
      change mfderiv IF IE i (e z) (mfderiv IF IF e z v) = J (v,0) at h
      rwa [hy] at h
    have hConst : μ ∘ i = (fun _ : Lt => c+t.val) := funext fun y' => y'.property
    have hCA : D.comp A = 0 := by
      have h := mfderiv_comp (I:=IF) (I':=IE) (I'':=IY) y
        (hμ.mdifferentiableAt (by simp))
        ((book_actual_transported_level_inclusion_smooth t P hF).mdifferentiableAt (by simp))
      have hZero : (mfderiv IF IY (μ ∘ i) y : F →L[ℝ] Y) = 0 := by
        rw [hConst]
        exact mfderiv_const
      exact h.symm.trans hZero
    ext w
    change (∃ v : F, A v = w) ↔ D w = 0
    constructor
    · rintro ⟨v,rfl⟩
      exact DFunLike.congr_fun hCA v
    · intro hw
      have hV : J (B w) = w := DFunLike.congr_fun hJ w
      have hK : (B w).2 = 0 := by
        have H : D (J (B w)) = (B w).2 := DFunLike.congr_fun hclk (B w)
        simpa only [hV,hw] using H.symm
      have hBw : ((B w).1,0) = B w := Prod.ext rfl hK.symm
      exact ⟨mfderiv IF IF e z (B w).1,(hH (B w).1).trans ((congrArg J hBw).trans hV)⟩
  · have h := book_actual_physical_clock_tangent_right_split (F:=F) P hμ hF q
    change (mfderiv IE IY μ (g q) : E →L[ℝ] Y).comp
      (bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q) = ContinuousLinearMap.id ℝ Y at h
    rw [hx] at h
    exact h

end Cannas.ActualBookNearbyFree
