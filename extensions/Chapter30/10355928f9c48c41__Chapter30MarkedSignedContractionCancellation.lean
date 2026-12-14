import CannasHarness.Chapter30MarkedPencilClockDerivative

/-! Actual signed Cartan cancellation in the original affine
coordinates: differentiate the true inverse-contraction equation
on its open locus, then use the original exterior cyclic identity
and the independently checked exact primitive. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 510000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)

theorem marked_actual_signed_contraction_spatial_derivative
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ (markedRadialCore O))
    (hα : DifferentiableAt ℝ α p) (u v : X) :
    let σ := fun q : X => markedAffinePencil B δ (q,t)
    let F := markedRelativeMoserVector B δ α
    fderiv ℝ σ p u ![F (p,t),v]+σ p ![markedSpatialVariation F (p,t) u,v] =
      -(fderiv ℝ α p u v) := by
  let σ := fun q : X => markedAffinePencil B δ (q,t)
  let F := markedRelativeMoserVector B δ α
  let j := fun q : X => F (q,t)
  let A := markedSpatialVariation F (p,t)
  let Dσ := fderiv ℝ σ p
  let Dα := fderiv ℝ α p
  let L : Two →L[ℝ] (X →L[ℝ] Cov) := markedTwoContract
  let Ev : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let a : X → ℝ := fun q => Ev (L (σ q) (j q))
  have hσ : HasFDerivAt σ Dσ p := by
    have hσ' := marked_pencil_slice_hasFDerivAt h.jointOpen h.pencilSmooth hp
    exact hσ'.differentiableAt.hasFDerivAt
  have hj : HasFDerivAt j A p := marked_spatial_variation_is_actual h.jointOpen h.fieldSmooth hp
  have hL : HasFDerivAt (fun q => L (σ q)) (L.comp Dσ) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := Two) (G := X →L[ℝ] Cov)
      (f := σ) (g := fun b => L b) p
      (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Two) (F := X →L[ℝ] Cov) L) hσ
  have ha : HasFDerivAt a (Ev.comp (((L (σ p)).comp A)+(L.comp Dσ).flip (j p))) p :=
    Ev.hasFDerivAt.comp p (hL.clm_apply hj)
  have hαv : HasFDerivAt (fun q => -(Ev (α q))) (-(Ev.comp Dα)) p :=
    (Ev.hasFDerivAt.comp p hα.hasFDerivAt).neg
  have hI : Tendsto (fun q : X => (q,t)) (𝓝 p) (𝓝 (p,t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hN : {q : X | (q,t) ∈ markedPencilLocus B δ (markedRadialCore O)} ∈ 𝓝 p :=
    hI (h.jointOpen.mem_nhds hp)
  have hEq : a =ᶠ[𝓝 p] fun q => -(Ev (α q)) := by
    filter_upwards [hN] with q hq
    change markedTwoContract (σ q) (F (q,t)) v = -(α q v)
    rw [markedTwoContract_apply]
    exact h.fieldEquation q t hq v
  have hEval := congrArg (fun H : X →L[ℝ] ℝ => H u) (ha.unique (hαv.congr_of_eventuallyEq hEq))
  change markedTwoContract (σ p) (A u) v+markedTwoContract (Dσ u) (j p) v =
    -(Dα u v) at hEval
  simp only [markedTwoContract_apply] at hEval
  change Dσ u ![j p,v]+σ p ![A u,v] = -(Dα u v)
  linarith only [hEval]

/-- Exact cancellation with the positive ∂tσ=δ and negative
inverse-contraction sign. It uses closedness of the literal pencil
and dα=δ as a separate, explicitly checked hypothesis. -/
theorem marked_actual_signed_pencil_variational_cancel
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ (markedRadialCore O))
    (hα : DifferentiableAt ℝ α p) (hExt : markedExteriorOne α p = δ p) (u v : X) :
    let σ := fun q : X => markedAffinePencil B δ (q,t)
    let F := markedRelativeMoserVector B δ α
    let A := markedSpatialVariation F (p,t)
    fderiv ℝ σ p (F (p,t)) ![u,v]+δ p ![u,v]+σ p ![A u,v]+σ p ![u,A v] = 0 := by
  let σ := fun q : X => markedAffinePencil B δ (q,t)
  let F := markedRelativeMoserVector B δ α
  let a := F (p,t)
  let A := markedSpatialVariation F (p,t)
  have hu : fderiv ℝ σ p u ![a,v]+σ p ![A u,v] = -(fderiv ℝ α p u v) :=
    marked_actual_signed_contraction_spatial_derivative ρ η h hp hα u v
  have hv : fderiv ℝ σ p v ![a,u]+σ p ![A v,u] = -(fderiv ℝ α p v u) :=
    marked_actual_signed_contraction_spatial_derivative ρ η h hp hα v u
  have hC := markedExteriorTwo_cyclic σ p u a v (h.pencilClosed p t hp)
  have hD := markedExteriorOne_on_slots hα.hasFDerivAt u v
  rw [hExt,markedOneDerivativePair_apply] at hD
  rw [markedTwo_slotsSwap (σ p) u (A v)] at hv
  change fderiv ℝ σ p a ![u,v]+δ p ![u,v]+σ p ![A u,v]+σ p ![u,A v] = 0
  linarith only [hu,hv,hC,hD]

end Cannas.ActualCoisotropicAffine
