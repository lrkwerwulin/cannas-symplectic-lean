import CannasHarness.Chapter27ActualHW21OriginalRealMomentFlow
import CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
import Mathlib.Analysis.Calculus.MeanValue

/-! §27.2 Exercise: the *actual* moment components of the original
coordinate torus. Derive all-time Hamiltonian orbits and literal Poisson
values on the original manifold, not on a replacement linear model. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualToricIntegrability
open Ch27HW21RealHessian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,B)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance toricIntegratorAtlas : ChartedSpace B T := standardCircleProductChartedSpace K
local instance toricIntegratorManifold :
    IsManifold 𝓘(ℝ,CircleProductModel K) ∞ (K → Circle) := standardCircleProductIsManifold K

/-- The genuine one-parameter orbit in the original, inherited torus atlas. -/
def actualToricOrbit (ψ : SmoothAction B T E M) (x : K → ℝ) (p : M) (t : ℝ) : M :=
  ψ.action (hw21RealLine x t) p

theorem actualToricOrbit_smooth (ψ : SmoothAction B T E M) (x : K → ℝ) (p : M) :
    ContMDiff IR IM ∞ (actualToricOrbit ψ x p) :=
  ψ.smooth.comp ((hw21RealLine_smooth x).prodMk contMDiff_const)

theorem actualToricOrbit_zero (ψ : SmoothAction B T E M) (x : K → ℝ) (p : M) :
    actualToricOrbit ψ x p 0 = p := by
  simp only [actualToricOrbit,hw21RealLine_zero,ψ.one]

theorem actualToricOrbit_add (ψ : SmoothAction B T E M) (x : K → ℝ) (p : M) (s t : ℝ) :
    actualToricOrbit ψ x p (s+t) = actualToricOrbit ψ x (actualToricOrbit ψ x p t) s := by
  simp only [actualToricOrbit,hw21RealLine_add,ψ.mul]

/-- Move the exact time-zero derivative by the original time translation.
This proves the integral-curve derivative at *every* real time, not just
stationarity or an infinitesimal identity at the initial point. -/
theorem actualToricOrbit_integralCurve (ψ : SmoothAction B T E M) (x : K → ℝ) (p : M) :
    IsMIntegralCurve (I := IM) (actualToricOrbit ψ x p)
      (ψ.fundamental (actualStockPeriodExponentialJet x)) := by
  intro t
  let O := actualToricOrbit ψ x p
  let q := O t
  let shift : ℝ → ℝ := fun s => s-t
  have hshift : HasMFDerivAt IR IR shift t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const t).hasMFDerivAt
  have hz : shift t = 0 := sub_self t
  have hd : HasMFDerivAt IR IM (actualToricOrbit ψ x q) (shift t)
      (toSpanSingleton ℝ (ψ.fundamental (actualStockPeriodExponentialJet x) q)) := by
    rw [hz]
    exact hw21RealOrbit_unitJet ψ x q
  have he : actualToricOrbit ψ x q ∘ shift = O := by
    funext r
    exact (actualToricOrbit_add ψ x p (r-t) t).symm.trans
      (congrArg O (sub_add_cancel r t))
  have hc := hd.comp t hshift
  rw [he] at hc
  exact hc.congr_mfderiv (by rfl)

/-- The fundamental vector is a smooth section of the original tangent
bundle. It is obtained by applying the actual tangent map of the action
to the unit tangent and the zero spatial tangent. -/
def actualToricFundamentalField [IsManifold IM ∞ M] (ψ : SmoothAction B T E M) (u : B) :
    SmoothVectorField E M where
  atPoint p := ψ.fundamental u p
  smooth := by
    let v : TangentBundle IT T := ⟨1,u⟩
    let Z : M → TangentBundle IM M := Bundle.zeroSection E (TangentSpace IM)
    have hZ : ContMDiff IM (IM).tangent ∞ Z := Bundle.contMDiff_zeroSection ℝ (TangentSpace IM)
    let ins : M → TangentBundle ((IT).prod IM) (T × M) :=
      fun p => (equivTangentBundleProd IT T IM M).symm (v,Z p)
    have hins : ContMDiff IM ((IT).prod IM).tangent ∞ ins :=
      contMDiff_equivTangentBundleProd_symm.comp (contMDiff_const.prodMk hZ)
    let f : T × M → M := fun z => ψ.action z.1 z.2
    have hf : ContMDiff ((IT).prod IM) IM ∞ f := ψ.smooth
    have htf := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hins
    have he : tangentMap ((IT).prod IM) IM f ∘ ins =
        fun p => (⟨p,ψ.fundamental u p⟩ : TangentBundle IM M) := by
      funext p
      let i : T → T × M := fun g => (g,p)
      have hi : MDifferentiableAt IT ((IT).prod IM) i (1:T) :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have hfi := hf.mdifferentiableAt (x := i 1) (by simp)
      have h := tangentMap_comp_at (f := i) (g := f) v hfi hi
      have he' : tangentMap IT ((IT).prod IM) i v = ins p := tangentMap_prod_left
      rw [he'] at h
      have he'' : tangentMap IT IM (f ∘ i) v =
          (⟨p,ψ.fundamental u p⟩ : TangentBundle IM M) := by
        unfold tangentMap
        change (⟨ψ.action 1 p,ψ.fundamental u p⟩ : TangentBundle IM M) = _
        exact congrArg (fun q : M => (⟨q,(show E from ψ.fundamental u p)⟩ : TangentBundle IM M)) (ψ.one p)
      exact h.symm.trans he''
    rwa [he] at htf

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "C" => (B →L[ℝ] ℝ)

/-- The scalar μ^u and its true fundamental field satisfy the original
positive contraction equation of §§18.1 and 22.1. -/
theorem actualToricMoment_hamiltonianField (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ) (u : B) :
    IsHamiltonianVectorField w (fun p => μ p u) (actualToricFundamentalField ψ u) := by
  let L : C →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  exact ⟨L.contDiff.contMDiff.comp hμ.smooth,fun p a => (hμ.hamiltonian u p a).symm⟩

/-- A direct consequence of true coadjoint equivariance, using the
identity adjoint of the same native torus. -/
theorem actualToricMoment_constant_on_orbit (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ) (g : T) (p : M) :
    μ (ψ.action g p) = μ p := by
  ext u
  exact (hμ.equivariant g p u).trans (congrArg (μ p) (actualAbelianAdjointAtOne_apply g⁻¹ u))

/-- Native derivative of each actual moment along each genuine
Hamiltonian direction vanishes; no full-rank hypothesis. -/
theorem actualToricMoment_cross_direction (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ)
    (u v : B) (p : M) :
    mfderiv IM IR (fun q => μ q u) p (ψ.fundamental v p) = 0 := by
  let o : T → M := fun g => ψ.action g p
  let L : M → ℝ := fun q => μ q u
  have ho : ContMDiff IT IM ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hL : ContMDiff IM IR ∞ L := (actualToricMoment_hamiltonianField ψ w μ hμ u).1
  have he : L ∘ o = fun _ : T => μ p u :=
    funext (fun g => congrArg (fun z : C => z u) (actualToricMoment_constant_on_orbit ψ w μ hμ g p))
  have hc := mfderiv_comp (1:T) (hL.mdifferentiableAt (by simp)) (ho.mdifferentiableAt (by simp))
  rw [he,mfderiv_const] at hc
  have h1 : o 1 = p := ψ.one p
  rw [h1] at hc
  exact (congrArg (fun H : B →L[ℝ] ℝ => H v) hc).symm

/-- The actual bracket values of Definition 18.5. The actual original
Hamiltonian fields can be used, or any two smooth fields satisfying
Definition 18.1: nondegeneracy uniquely identifies their tangent values. -/
theorem actualToricMoment_pairwise_poisson (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ)
    (u v : B) (X Y : SmoothVectorField E M)
    (hX : IsHamiltonianVectorField w (fun p => μ p u) X)
    (hY : IsHamiltonianVectorField w (fun p => μ p v) Y) (p : M) :
    Form.eval₂ w.form p (X.atPoint p) (Y.atPoint p) = 0 := by
  have hu (a : B) (F : SmoothVectorField E M)
      (hF : IsHamiltonianVectorField w (fun q => μ q a) F) :
      F.atPoint p = ψ.fundamental a p := by
    apply sub_eq_zero.mp
    apply w.isSymplectic.2.2 p
    intro z
    let L : E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p).curryLeft
    have hh := congrArg (fun W : E [⋀^Fin 1]→L[ℝ] ℝ => W ![z])
      (map_sub L (F.atPoint p) (ψ.fundamental a p))
    simp only [ContinuousAlternatingMap.sub_apply] at hh
    change Form.eval₂ w.form p (F.atPoint p - ψ.fundamental a p) z =
      Form.eval₂ w.form p (F.atPoint p) z - Form.eval₂ w.form p (ψ.fundamental a p) z at hh
    rw [hh,hF.2 p z,← hμ.hamiltonian a p z,sub_self]
  rw [hu u X hX,hu v Y hY,← hμ.hamiltonian]
  exact actualToricMoment_cross_direction ψ w μ hμ u v p

/-- Every scalar component is constant on *any* native integral curve
of any other actual fundamental field, on the entire closed segment.
This is the original first integral condition, not merely the fact
that group-orbit values agree. -/
theorem actualToricMoment_firstIntegral (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ)
    (u v : B) (γ : ℝ → M) (a b : ℝ)
    (hγ : IsMIntegralCurveOn (I := IM) γ (ψ.fundamental v) (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    μ (γ s) u = μ (γ t) u := by
  let L : M → ℝ := fun q => μ q u
  have hL : ContMDiff IM IR ∞ L := (actualToricMoment_hamiltonianField ψ w μ hμ u).1
  have hder (r : ℝ) (hr : r ∈ Icc a b) : HasFDerivWithinAt (L ∘ γ) (0 : ℝ →L[ℝ] ℝ) (Icc a b) r := by
    have hh := ((hL.mdifferentiableAt (x := γ r) (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt r (hγ r hr)
    have hz :
        (mfderiv IM IR L (γ r) : E →L[ℝ] ℝ).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from ψ.fundamental v (γ r))) = 0 := by
      apply ContinuousLinearMap.ext
      intro c
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, map_smul, L, actualToricMoment_cross_direction ψ w μ hμ u v, smul_zero, zero_apply]
    rw [hz] at hh
    exact hh.hasFDerivWithinAt
  have hb := (convex_Icc a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder (fun _ _ => show ‖(0 : ℝ →L[ℝ] ℝ)‖ ≤ (0:ℝ) by simp) hs ht
  have hh : ‖(L ∘ γ) t - (L ∘ γ) s‖ ≤ 0 := by simpa only [zero_mul] using hb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm

#print axioms actualToricOrbit_integralCurve
#print axioms actualToricFundamentalField
#print axioms actualToricMoment_hamiltonianField
#print axioms actualToricMoment_cross_direction
#print axioms actualToricMoment_pairwise_poisson
#print axioms actualToricMoment_firstIntegral
end CannasHarness.Smooth.Ch27ActualToricIntegrability
