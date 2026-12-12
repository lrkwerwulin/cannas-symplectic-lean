import CannasHarness.Chapter30ActualMomentWindowCanonicalLevel

/-! Exact jets for the actual phase product: left translation sends
a Lie direction to the literal orbit direction, and the moment
differential on that product is the derivative of the true slice
moment on the second coordinate. The sign is the original one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualFreePhaseReduction Ch30ActualNativeOrbitWindow

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)

def actualCoareaLeftPhaseJet
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G => t.1*t.2)) (g : G) :
    D ≃L[ℝ] D :=
  (actualNativeGroupLeftTranslation g hmul).isLocalDiffeomorph.mfderivToContinuousLinearEquiv
    (by simp) (1:G)

omit [IsManifold IS ∞ M] in
theorem actual_original_phase_left_jet_is_fundamental
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G => t.1*t.2))
    (g : G) (x : X) (u : D) :
    (mfderiv IP IS W.ambient (g,x) : (D×B)→L[ℝ]ES)
        (actualCoareaLeftPhaseJet hmul g u,0) =
      ψ.fundamental u (W.ambient (g,x)) := by
  let L := actualNativeGroupLeftTranslation g hmul
  let b : G→G×X := fun t => (t,x)
  let J₁ : D→L[ℝ](D×B) := (ContinuousLinearMap.id ℝ D).prod 0
  have hL : L (1:G) = g := mul_one g
  have h₁ : HasMFDerivAt ID IP b (L 1) J₁ :=
    (hasMFDerivAt_id (I:=ID) (L 1)).prodMk (hasMFDerivAt_const (I:=ID) (I':=IB) x (L 1))
  have h₂ : HasMFDerivAt ID ID L 1 (actualCoareaLeftPhaseJet hmul g).toContinuousLinearMap :=
    (L.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hF : HasMFDerivAt IP IS W.ambient (b (L 1)) (mfderiv IP IS W.ambient (b (L 1))) :=
    (W.ambient_localDiff.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have H := (hF.comp (1:G) (h₁.comp (1:G) h₂)).mfderiv
  have he : W.ambient ∘ (b ∘ L) = fun t => ψ.action t (W.ambient (g,x)) := by
    funext t
    change W.ambient (g*t,x) = ψ.action t (W.ambient (g,x))
    rw [W.ambient_apply, W.ambient_apply, mul_comm g t, ψ.mul]
  rw [he] at H
  have hb : b (L 1) = (g,x) := congrArg b hL
  rw [hb] at H
  exact (DFunLike.congr_fun H u).symm

variable {w : SymplecticForm (RealCoordinates (2*n)) M} (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)

include hμ in
theorem actual_original_phase_left_contraction
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G => t.1*t.2))
    (g : G) (x : X) (u : D) (v : D×B) :
    let L : (D×B)→L[ℝ]ES := mfderiv IP IS W.ambient (g,x)
    let Q : B→L[ℝ]TD := mfderiv IB Iμ (W.moment μ) x
    Form.eval₂ w.form (W.ambient (g,x)) (L (actualCoareaLeftPhaseJet hmul g u,0)) (L v) =
      Q v.2 u := by
  let L : (D×B)→L[ℝ]ES := mfderiv IP IS W.ambient (g,x)
  let p := W.ambient (g,x)
  let m := W.moment μ
  let P : ES→L[ℝ]TD := mfderiv IS Iμ μ p
  let Q : B→L[ℝ]TD := mfderiv IB Iμ m x
  let A : TD→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have hφ : HasMFDerivAt IS Iμ μ p P :=
    (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hH := (A.hasFDerivAt.hasMFDerivAt.comp p hφ).mfderiv
  have h1 : (mfderiv IS 𝓘(ℝ,ℝ) (fun q : M => μ q u) p : ES→L[ℝ]ℝ)
      = A.comp P := hH
  have h2 : P (L v) u = Form.eval₂ w.form p (ψ.fundamental u p) (L v) := by
    have hv := DFunLike.congr_fun h1 (L v)
    exact hv.symm.trans (hμ.hamiltonian u p (L v))
  have hF := (W.ambient_localDiff.contMDiff.mdifferentiableAt (by simp)
    (x:=(g,x))).hasMFDerivAt
  have hm := ((hμ.smooth.comp W.slice_smooth).mdifferentiableAt (by simp) (x:=x)).hasMFDerivAt
  have hs : HasMFDerivAt IP IB (Prod.snd : G×X→X) (g,x) (ContinuousLinearMap.snd ℝ D B) :=
    hasMFDerivAt_snd (I:=ID) (I':=IB) (g,x)
  have hEq := actual_original_phase_moment_factors ψ w μ hμ W.slice W.ambient W.projection_eq
  have hA : (mfderiv IP Iμ (μ∘W.ambient) (g,x) : (D×B)→L[ℝ]TD) = P.comp L :=
    (hφ.comp (g,x) hF).mfderiv
  have hB : (mfderiv IP Iμ (m∘(Prod.snd : G×X→X)) (g,x) : (D×B)→L[ℝ]TD) =
      Q.comp (ContinuousLinearMap.snd ℝ D B) := (hm.comp (g,x) hs).mfderiv
  rw [hEq] at hA
  have hd := hA.symm.trans hB
  change Form.eval₂ w.form p (L (actualCoareaLeftPhaseJet hmul g u,0)) (L v) = Q v.2 u
  have hv : L (actualCoareaLeftPhaseJet hmul g u,0) = ψ.fundamental u p :=
    actual_original_phase_left_jet_is_fundamental W hmul g x u
  exact (congrArg (fun k : ES => Form.eval₂ w.form p k (L v)) hv).trans
    (h2.symm.trans (congrArg (fun l : TD => l u) (DFunLike.congr_fun hd v)))

#print axioms actualCoareaLeftPhaseJet
#print axioms actual_original_phase_left_jet_is_fundamental
#print axioms actual_original_phase_left_contraction
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
