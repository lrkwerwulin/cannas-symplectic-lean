import CannasHarness.MomentDualCoordinate

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27MomentDirectionCoordinates
open Ch27TorusNativeOneParameter Ch27IntegralPivot

/-- Pivot coordinates on the actual moment target, with the height last
and the rational-line quotient first. -/
def pivotSplit {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) (hj : d j ≠ 0) :
    TorusVector (n+1) ≃L[ℝ] TorusVector n × ℝ := by
  let P : TorusVector (n+1) →L[ℝ] TorusVector n :=
    ContinuousLinearMap.pi fun i ↦ (d j : ℝ) • ContinuousLinearMap.proj (j.succAbove i) -
      (d (j.succAbove i) : ℝ) • ContinuousLinearMap.proj j
  let L := P.prod (ContinuousLinearMap.proj j : TorusVector (n+1) →L[ℝ] ℝ)
  have hL (y : TorusVector (n+1)) : L y = (pivotDual d j y, y j) := rfl
  have hd : (d j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  let R (p : TorusVector n × ℝ) : TorusVector (n+1) :=
    j.insertNth p.2 fun i ↦ (p.1 i + (d (j.succAbove i) : ℝ) * p.2) / (d j : ℝ)
  have hr : RightInverse R L := by
    rintro ⟨b,h⟩
    rw [hL]
    apply Prod.ext
    · funext i
      change (d j : ℝ) * R (b,h) (j.succAbove i) - (d (j.succAbove i) : ℝ) * R (b,h) j = b i
      simp only [R, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [mul_comm (d j : ℝ), div_mul_cancel₀ _ hd]
      ring
    · change R (b,h) j = h
      exact Fin.insertNth_apply_same _ _ _
  have hi : Injective L := by
    intro x y h
    rw [hL, hL] at h
    have hs : x j = y j := congrArg Prod.snd h
    funext i
    refine j.succAboveCases hs (fun k ↦ ?_) i
    have hh : pivotDual d j x k = pivotDual d j y k := congrFun (congrArg Prod.fst h) k
    change (d j : ℝ) * x (j.succAbove k) - _ = (d j : ℝ) * y (j.succAbove k) - _ at hh
    rw [hs, sub_left_inj] at hh
    exact mul_left_cancel₀ hd hh
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hr.surjective⟩).toContinuousLinearEquiv

theorem pivotSplit_apply {n : ℕ} (d : Fin (n+1) → ℤ) (j : Fin (n+1)) (hj : d j ≠ 0)
    (y : TorusVector (n+1)) : pivotSplit d j hj y = (pivotDual d j y, y j) := rfl

/-- We include zero as a multiple of any nonzero integral vector, so no
punctured-density argument is needed. -/
def integralLines (n : ℕ) : Set (TorusVector (n+1)) :=
  {y | ∃ z : Fin (n+1) → ℤ, z ≠ 0 ∧ ∃ t : ℝ, y = t • (fun i ↦ (z i : ℝ))}

theorem integralLines_dense (n : ℕ) : Dense (integralLines n) := by
  have hD : DenseRange (Pi.map (fun _ : Fin (n+1) ↦ (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  apply hD.mono
  rintro _ ⟨q,rfl⟩
  let D : ℕ := ∏ i, (q i).den
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (q i).den_nz)
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
  let z : Fin (n+1) → ℤ := fun i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hq : Pi.map (fun _ : Fin (n+1) ↦ (Rat.cast : ℚ → ℝ)) q =
      (D : ℝ)⁻¹ • (fun i ↦ (z i : ℝ)) := by
    funext i
    change (q i : ℝ) = (D : ℝ)⁻¹ * (z i : ℝ)
    have hdn : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun k ↦ (q k).den) (Finset.mem_univ i)
    have hmul : ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = D := by
      exact_mod_cast Nat.div_mul_cancel hdn
    have hd : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
    rw [Rat.cast_def]
    apply (div_eq_iff hd).2
    dsimp only [z]
    rw [Int.cast_mul, Int.cast_natCast]
    symm
    calc
      _ = ((q i).num : ℝ) * ((D : ℝ)⁻¹ *
          (((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ))) := by ring
      _ = _ := by rw [hmul, inv_mul_cancel₀ hDr, mul_one]
  by_cases hz : z = 0
  · let z₀ : Fin (n+1) → ℤ := Pi.single (0 : Fin (n+1)) (1 : ℤ)
    have hz₀ : z₀ ≠ 0 := by
      intro h
      have hh := congrFun h 0
      change z₀ 0 = 0 at hh
      have h1 : z₀ 0 = 1 := by simp [z₀]
      rw [h1] at hh
      exact one_ne_zero hh
    refine ⟨z₀,hz₀,0,?_⟩
    rw [hq, hz, zero_smul]
    funext i
    change (D : ℝ)⁻¹ * ((0 : ℤ) : ℝ) = 0
    rw [Int.cast_zero, mul_zero]
  · exact ⟨z,hz,(D : ℝ)⁻¹,hq⟩

variable {E W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace M] [ChartedSpace E M]

/-- With trivial corners on the model spaces, the actual manifold derivative
is the ordinary derivative of the function in its preferred source chart. -/
theorem hasFDerivAt_in_chart_of_mdifferentiable {f : M → W} {p : M}
    (h : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,W) f p) :
    HasFDerivAt (f ∘ (chartAt E p).symm)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) f p) (chartAt E p p) := by
  have h' := h.hasMFDerivAt.2
  change HasFDerivWithinAt (f ∘ (chartAt E p).symm)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) f p) (range (@id E)) (chartAt E p p) at h'
  rw [range_id, hasFDerivWithinAt_univ] at h'
  exact h'

end CannasHarness.Smooth.Ch27MomentDirectionCoordinates
