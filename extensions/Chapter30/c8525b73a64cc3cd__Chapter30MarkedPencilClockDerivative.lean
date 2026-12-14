import CannasHarness.Chapter30MarkedActualJointC1

/-! The genuine joint derivative of the original affine pencil
splits into the spatial derivative and its literal signed time
coefficient. In particular it applies on a closed real interval
to any actual differentiable path that remains in the open locus. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 390000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff

variable {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)

/-- Native derivative for the spatial slice of this literal pencil,
obtained from the smooth joint field on its open domain. -/
theorem marked_pencil_slice_hasFDerivAt
    {D : Set (X × ℝ)} {B δ : X → Two}
    (hD : IsOpen D) (hσ : ContDiffOn ℝ ∞ (markedAffinePencil B δ) D)
    {p : X} {t : ℝ} (hp : (p,t) ∈ D) :
    HasFDerivAt (fun q => markedAffinePencil B δ (q,t))
      ((fderiv ℝ (markedAffinePencil B δ) (p,t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) p := by
  have hT : HasFDerivAt (markedAffinePencil B δ) (fderiv ℝ (markedAffinePencil B δ) (p,t)) (p,t) :=
    (((hσ (p,t) hp).contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hι : HasFDerivAt (fun q : X => (q,t)) (ContinuousLinearMap.inl ℝ X ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  exact hT.comp p hι

theorem marked_actual_pencil_unit_clock_direction
    {D : Set (X × ℝ)} {B δ : X → Two}
    (hD : IsOpen D) (hσ : ContDiffOn ℝ ∞ (markedAffinePencil B δ) D)
    {p a : X} {t : ℝ} (hp : (p,t) ∈ D) :
    fderiv ℝ (markedAffinePencil B δ) (p,t) (a,1) =
      fderiv ℝ (fun q => markedAffinePencil B δ (q,t)) p a+δ p := by
  let T := fderiv ℝ (markedAffinePencil B δ) (p,t)
  have hT : HasFDerivAt (markedAffinePencil B δ) T (p,t) :=
    (((hσ (p,t) hp).contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hι : HasDerivAt (fun s : ℝ => (p,s)) ((0:X),(1:ℝ)) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  have ht : T (0,1) = δ p :=
    (hT.comp_hasDerivAt t hι).unique (markedAffinePencil_timeDerivative B δ p t)
  have hX : T (a,0) = fderiv ℝ (fun q => markedAffinePencil B δ (q,t)) p a := by
    rw [(marked_pencil_slice_hasFDerivAt hD hσ hp).fderiv]
    rfl
  have hSpl : ((a,1):X × ℝ) = (a,0)+(0,1) := by simp
  change T (a,1) = _
  rw [hSpl,map_add,hX,ht]

/-- The actual norm-valued time derivative: the transport term in
the base plus the literal positive coefficient δ at the moving base. -/
theorem marked_actual_pencil_along_clock_derivative
    {D : Set (X × ℝ)} {B δ : X → Two}
    (hD : IsOpen D) (hσ : ContDiffOn ℝ ∞ (markedAffinePencil B δ) D)
    {γ : ℝ → X} {S : Set ℝ} {t : ℝ} {a : X}
    (hz : (γ t,t) ∈ D) (hγ : HasDerivWithinAt γ a S t) :
    HasDerivWithinAt (fun s => markedAffinePencil B δ (γ s,s))
      (fderiv ℝ (fun q => markedAffinePencil B δ (q,t)) (γ t) a+δ (γ t)) S t := by
  have hJ : HasFDerivAt (markedAffinePencil B δ)
      (fderiv ℝ (markedAffinePencil B δ) (γ t,t)) (γ t,t) :=
    (((hσ (γ t,t) hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  let g : ℝ → X × ℝ := fun s => (γ s,s)
  have hG : HasDerivWithinAt g (a,(1:ℝ)) S t := hγ.prodMk (hasDerivAt_id t).hasDerivWithinAt
  exact (hJ.comp_hasDerivWithinAt (f := g) t hG).congr_deriv
    (marked_actual_pencil_unit_clock_direction hD hσ hz)

end Cannas.ActualCoisotropicAffine
