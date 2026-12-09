import CannasHarness.Ch22KKSIntrinsicOrbitPairing
import CannasHarness.Ch22NativeMaurerChart
import CannasHarness.Ch22KKSChartSectionDomains
import CannasHarness.Ch22KKSWrittenMapDerivative
import CannasHarness.Ch22KKSGlobalGluing

/-! Cannas Homework 17(4),(5), p.139/PDF147:b003. The native KKS local
form is now instantiated on the actual group and actual intrinsic
coadjoint orbit derivatives. Given the genuine smooth orbit atlas and
a locally smooth right lift, all coordinate generator and adjoint
readouts are derived, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22NativeKKSPatch
open Ch22NativeCoadjointAction Ch22NativeGroupOrbitDerivative Ch22NativeAdjointBracket
  Ch22NativeAdjointDifferential Ch22KKSIntrinsicOrbitGenerator Ch22KKSIntrinsicOrbitPairing
  Ch22NativeMaurerChart Ch22KKSChartSectionDomains Ch22KKSWrittenMapDerivative
  Ch22KKSNativeLocal Ch22KKSGlobalGluing

variable {D R G O : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace O] [ChartedSpace R O] [IsManifold 𝓘(ℝ,R) ∞ O]

/-- The genuine negative-Maurer descent produces the original KKS
form on a real open neighborhood in the actual chosen orbit chart. -/
theorem native_kks_patch_of_actual_section
    (π : G → O) (j : O → D →L[ℝ] ℝ) (ξ₀ : D →L[ℝ] ℝ)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ π)
    (hj : ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ j)
    (hJ : Injective j)
    (hJi : ∀ q : O, Injective (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j q))
    (hVal : ∀ g : G, j (π g) = coadjoint g ξ₀)
    (lift : O → G) (hLift : RightInverse lift π)
    (s : O → G) {W : Set O} (hW : IsOpen W)
    (hs : ContMDiffOn 𝓘(ℝ,R) 𝓘(ℝ,D) ∞ s W) (hps : EqOn (π ∘ s) id W)
    (a : G) (b : O) (y : R) (hy : y ∈ (chartAt R b).target)
    (hyw : (chartAt R b).symm y ∈ W) (hys : s ((chartAt R b).symm y) ∈ (chartAt D a).source) :
    ∃ V : Set R, IsOpen V ∧ y ∈ V ∧ V ⊆ (chartAt R b).target ∧
      ∃ om : R → R [⋀^Fin 2]→L[ℝ] ℝ,
        KKSLocal V (genInChart (intrinsicGenerator (D := D) (R := R) π lift) b)
          (j ∘ (chartAt R b).symm) (tangentBracket (G := G)) om := by
  let c := chartAt D a
  let e := chartAt R b
  let f : D → R := e ∘ π ∘ c.symm
  let S : R → D := c ∘ s ∘ e.symm
  obtain ⟨U,V,hU,hV,hyV,hUc,hVe,hSrc,_hW,_hSc,hf,hS,hfV,hSU,hfS⟩ :=
    native_section_localization_with_domains π s hW hp hs hps a b y hy hyw hys
  let gen := intrinsicGenerator (D := D) (R := R) π lift
  let genC := genInChart gen b
  let χ : R → D →L[ℝ] ℝ := j ∘ e.symm
  let frame : D → D ≃L[ℝ] D := groupChartLeftFrame a
  let Ad : D → D ≃L[ℝ] D := fun z => adjointContinuous (D := D) (c.symm z)
  let emb : R → R →L[ℝ] (D →L[ℝ] ℝ) := fun t =>
    (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j (e.symm t)).comp (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e.symm t)
  have hβ (t : R) (ht : t ∈ V) :
      Injective (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e.symm t) := by
    intro u v h
    have h1 := chart_forward_backward_apply b (hVe ht) u
    have h2 := chart_forward_backward_apply b (hVe ht) v
    exact h1.symm.trans ((congrArg (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e (e.symm t)) h).trans h2)
  have hEmb (t : R) (ht : t ∈ V) : Injective (emb t) :=
    (hJi (e.symm t)).comp (hβ t ht)
  have hGen (t : R) (ht : t ∈ V) (X Y : D) :
      emb t (genC t X) Y = χ t (tangentBracket (G := G) Y X) := by
    let q := e.symm t
    have hh := chart_backward_forward_apply b q (e.map_target (hVe ht)) (gen q X)
    rw [show e q = t from e.right_inv (hVe ht)] at hh
    have hh' : mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e.symm t (genC t X) = gen q X := hh
    change (show D →L[ℝ] ℝ from mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j q
      (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e.symm t (genC t X))) Y = _
    rw [hh']
    exact intrinsicGenerator_pairing π j ξ₀ hp hj hVal lift hLift q X Y
  have hF (z : D) (hz : z ∈ U) (X : D) :
      fderivWithin ℝ f U z (frame z X) = genC (f z) (Ad z X) := by
    let g := c.symm z
    let q := π g
    have hpq : q ∈ e.source := hSrc hz
    have hpz : e.symm (f z) = q := e.left_inv hpq
    have hcf := chart_backward_forward_apply a g (c.map_target (hUc hz)) (leftField X g)
    rw [show c g = z from c.right_inv (hUc hz)] at hcf
    have hcv : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm z (frame z X) = leftField X g := by
      rw [groupChartLeftFrame_apply a (hUc hz)]
      exact hcf
    have hd := fderivWithin_written_actual_map π hp a b hU hz (hUc hz) hpq
    rw [hd]
    change mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e q
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π g (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm z (frame z X))) = _
    rw [hcv]
    have hπA : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π g (leftField X g) = rightGenerator (D := D) (R := R) π g (Ad z X) :=
      derivative_left_frame_eq_rightGenerator_adjoint π hp g X
    rw [hπA]
    have hLift' : gen q = rightGenerator (D := D) (R := R) π g :=
      intrinsicGenerator_at_lift π j hJ ξ₀ hVal lift hLift g
    rw [← hLift']
    change mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e q (gen q (Ad z X)) =
      mfderiv 𝓘(ℝ,R) 𝓘(ℝ,R) e (e.symm (f z)) (gen (e.symm (f z)) (Ad z X))
    rw [hpz]
  have hCov (z : D) (hz : z ∈ U) (X : D) : χ (f z) (Ad z X) = ξ₀ X := by
    let g := c.symm z
    have hpq : π g ∈ e.source := hSrc hz
    change j (e.symm (e (π g))) (adjointContinuous (D := D) g X) = _
    rw [e.left_inv hpq,hVal g,coadjoint_eq_inverse_adjoint]
    exact inverse_adjoint_covector_pairing ξ₀ g X
  have hBrAd (z : D) (_hz : z ∈ U) (X Y : D) :
      tangentBracket (G := G) (Ad z X) (Ad z Y) = Ad z (tangentBracket (G := G) X Y) :=
    (adjoint_preserves_tangentBracket (c.symm z) X Y).symm
  have hInv : ContDiffOn ℝ ∞ (fun z => (frame z).symm.toContinuousLinearMap) U :=
    (groupChartLeftFrame_inv_contDiffOn a).mono hUc
  have hFrame (X : D) : DifferentiableOn ℝ (fun z => frame z X) U := by
    have hConst : ContDiffOn ℝ ∞ (fun _ : D => X) U := contDiffOn_const
    exact (((groupChartLeftFrame_contDiffOn a).mono hUc).clm_apply hConst).differentiableOn (by simp)
  have hB (z : D) (hz : z ∈ U) (X Y : D) :
      fderivWithin ℝ (fun t => frame t Y) U z (frame z X) -
      fderivWithin ℝ (fun t => frame t X) U z (frame z Y) =
      frame z (tangentBracket (G := G) X Y) := by
    have h := groupChartLeftFrame_bracket a (hUc hz) X Y
    rw [fderivWithin_of_isOpen c.open_target (hUc hz),fderivWithin_of_isOpen c.open_target (hUc hz)] at h
    rw [fderivWithin_of_isOpen hU hz,fderivWithin_of_isOpen hU hz]
    exact h
  obtain ⟨om,ho,_⟩ := local_kks_of_adjoint_maurer f S hU hV hf hS hfV hSU hfS ξ₀ frame Ad genC χ
    (tangentBracket (G := G)) (tangentBracket_skew (G := G)) emb hEmb hGen hInv hFrame hB hF hCov hBrAd
  exact ⟨V,hV,hyV,hVe,om,ho⟩

end CannasHarness.Smooth.Ch22NativeKKSPatch
