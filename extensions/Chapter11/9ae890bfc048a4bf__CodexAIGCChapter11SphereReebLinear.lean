import CannasHarness.CodexAIGCChapter11SphereData

/-! The linear calculation underlying Cannas da Silva §11.1, PDF p.71:b012
and p.72:b001. The forward coordinates match the frozen ambient form. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold InnerProductSpace

namespace CannasHarness.Smooth.Ch11Sphere

private abbrev coordSplit (n : ℕ) :
    (Fin (n + 1) ⊕ Fin (n + 1)) ≃ Fin ((2 * n + 1) + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private abbrev xIndex := sphereXIndex
private abbrev yIndex := sphereYIndex

private theorem split_left (n : ℕ) (i : Fin (n + 1)) :
    coordSplit n (.inl i) = xIndex n i := by
  apply Fin.ext
  rfl

private theorem split_right (n : ℕ) (i : Fin (n + 1)) :
    coordSplit n (.inr i) = yIndex n i := by
  apply Fin.ext
  rfl

/-- Multiplication by (i) in the genuine paired real coordinates. -/
def quarterTurn (n : ℕ) : ReebSphereAmbient n →L[ℝ] ReebSphereAmbient n :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦
      match (coordSplit n).symm k with
      | .inl i => -(EuclideanSpace.proj (yIndex n i))
      | .inr i => EuclideanSpace.proj (xIndex n i))

private theorem quarterTurn_apply (n : ℕ) (p : ReebSphereAmbient n)
    (k : Fin ((2 * n + 1) + 1)) :
    quarterTurn n p k =
      match (coordSplit n).symm k with
      | .inl i => -(p (yIndex n i))
      | .inr i => p (xIndex n i) := by
  change ((match (coordSplit n).symm k with
    | .inl i => -(EuclideanSpace.proj (yIndex n i))
    | .inr i => EuclideanSpace.proj (xIndex n i)) : ReebSphereAmbient n →L[ℝ] ℝ) p = _
  split <;> rfl

@[simp] theorem quarterTurn_x (n : ℕ) (p : ReebSphereAmbient n) (i : Fin (n + 1)) :
    quarterTurn n p (xIndex n i) = -p (yIndex n i) := by
  rw [← split_left, quarterTurn_apply, Equiv.symm_apply_apply]

@[simp] theorem quarterTurn_y (n : ℕ) (p : ReebSphereAmbient n) (i : Fin (n + 1)) :
    quarterTurn n p (yIndex n i) = p (xIndex n i) := by
  rw [← split_right, quarterTurn_apply, Equiv.symm_apply_apply]

@[simp] theorem quarterTurn_sq (n : ℕ) (p : ReebSphereAmbient n) :
    quarterTurn n (quarterTurn n p) = -p := by
  ext k
  obtain ⟨a, rfl⟩ := (coordSplit n).surjective k
  rcases a with a | a
  · rw [split_left]
    change quarterTurn n (quarterTurn n p) (xIndex n a) = -p (xIndex n a)
    rw [quarterTurn_x, quarterTurn_y]
  · rw [split_right]
    change quarterTurn n (quarterTurn n p) (yIndex n a) = -p (yIndex n a)
    rw [quarterTurn_y, quarterTurn_x]

private theorem sum_xy (n : ℕ) (f : Fin ((2 * n + 1) + 1) → ℝ) :
    (∑ k, f k) = (∑ i, f (xIndex n i)) + ∑ i, f (yIndex n i) := by
  rw [← (coordSplit n).sum_comp f, Fintype.sum_sum_type]
  simp only [split_left, split_right]

theorem inner_coords (n : ℕ) (p q : ReebSphereAmbient n) :
    ⟪p,q⟫_ℝ = ∑ i, (p (xIndex n i) * q (xIndex n i) + p (yIndex n i) * q (yIndex n i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_xy n, Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [mul_comm]

theorem inner_quarterTurn (n : ℕ) (p q : ReebSphereAmbient n) :
    ⟪quarterTurn n p,q⟫_ℝ =
      ∑ i, (p (xIndex n i) * q (yIndex n i) - p (yIndex n i) * q (xIndex n i)) := by
  rw [inner_coords]
  apply Finset.sum_congr rfl
  intro i _
  rw [quarterTurn_x, quarterTurn_y]
  ring

theorem inner_quarterTurn_self (n : ℕ) (p : ReebSphereAmbient n) :
    ⟪quarterTurn n p,p⟫_ℝ = 0 := by
  rw [inner_quarterTurn]
  apply Finset.sum_eq_zero
  intro i _
  ring

theorem inner_quarterTurn_quarterTurn (n : ℕ) (p q : ReebSphereAmbient n) :
    ⟪quarterTurn n p,quarterTurn n q⟫_ℝ = ⟪p,q⟫_ℝ := by
  rw [inner_coords, inner_coords n p q]
  apply Finset.sum_congr rfl
  intro i _
  rw [quarterTurn_x, quarterTurn_x, quarterTurn_y, quarterTurn_y]
  ring

private def sigmaLinear (n : ℕ) : ReebSphereAmbient n →L[ℝ]
    (ReebSphereAmbient n [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ReebSphereAmbient n)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((1 / 2 : ℝ) • ∑ i : Fin (n + 1),
      ((EuclideanSpace.proj (xIndex n i) : ReebSphereAmbient n →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (yIndex n i)) -
       (EuclideanSpace.proj (yIndex n i) : ReebSphereAmbient n →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (xIndex n i))))

/-- The exact ambient form, with its trivially modeled tangent spaces expressed
as the underlying vector space for ordinary differential calculus. -/
def ambientSigma (n : ℕ) (p : ReebSphereAmbient n) : ReebSphereAmbient n [⋀^Fin 1]→L[ℝ] ℝ :=
  reebSphereAmbientForm n p

theorem sigma_eq_linear (n : ℕ) :
    ambientSigma n = (sigmaLinear n : ReebSphereAmbient n →
      ReebSphereAmbient n [⋀^Fin 1]→L[ℝ] ℝ) := by
  funext p
  unfold ambientSigma reebSphereAmbientForm sigmaLinear
  change ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) _ =
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) _
  congr 1
  simp [xIndex, yIndex]

theorem sigma_eval (n : ℕ) (p v : ReebSphereAmbient n) :
    Form.eval₁ (reebSphereAmbientForm n) p v = (1 / 2 : ℝ) * ⟪quarterTurn n p,v⟫_ℝ := by
  rw [inner_quarterTurn]
  change (((1 / 2 : ℝ) • ∑ i : Fin (n + 1),
      ((p (xIndex n i)) • EuclideanSpace.proj (yIndex n i) -
        (p (yIndex n i)) • EuclideanSpace.proj (xIndex n i))) :
          ReebSphereAmbient n →L[ℝ] ℝ) v = _
  simp [smul_eq_mul, Finset.sum_sub_distrib]

theorem sigma_differentiable (n : ℕ) (p : ReebSphereAmbient n) :
    DifferentiableAt ℝ (ambientSigma n) p := by
  rw [sigma_eq_linear]
  exact (sigmaLinear n).differentiableAt

/-- The factor 1/2 disappears on alternation, with the source's sign convention. -/
theorem sigma_extDeriv_eval (n : ℕ) (p u v : ReebSphereAmbient n) :
    extDeriv (ambientSigma n) p ![u,v] = ⟪quarterTurn n u,v⟫_ℝ := by
  rw [extDeriv, sigma_eq_linear, ContinuousLinearMap.fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h (w z : ReebSphereAmbient n) :
      (sigmaLinear n w) ![z] = (1 / 2 : ℝ) * ⟪quarterTurn n w,z⟫_ℝ := by
    rw [← sigma_eq_linear]
    exact sigma_eval n w z
  change (1 : ℤ) • (sigmaLinear n u) ![v] + (-1 : ℤ) • (sigmaLinear n v) ![u] = _
  rw [one_zsmul, neg_one_zsmul, h, h, inner_quarterTurn, inner_quarterTurn]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CannasHarness.Smooth.Ch11Sphere
