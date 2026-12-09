import CannasHarness.CodexAIGCChapter30CircleSmoothTransitionLifts

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch30Chern
section Family

variable {E P B F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]

private local instance : ChartedSpace (ℝ × E) (ℝ × P) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × P)
  infer_instance

/-- The actual manifold derivative of a smooth real-parameter family
evaluated on a varying scalar and a varying base point. -/
theorem mfderiv_smoothFamily_apply (U : ℝ × P → P) (t : B → ℝ) (p : B → P)
    (x : B)
    (hU : MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) U (t x,p x))
    (ht : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) t x)
    (hp : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) p x) (v : F) :
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (fun y => U (t y,p y)) x v =
      @Add.add E _ (@SMul.smul ℝ E _ (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) t x v)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun a : ℝ => U (a,p x)) (t x) (1 : ℝ)))
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : P => U (t x,q)) (p x) :
        E →L[ℝ] E) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p x v)) := by
  let L : (ℝ × E) →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) U (t x,p x)
  have hdt := ht.hasMFDerivAt.prodMk hp.hasMFDerivAt
  have hmain : mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (fun y => U (t y,p y)) x v =
      L (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) t x v,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p x v) :=
    DFunLike.congr_fun (hU.hasMFDerivAt.comp x hdt).mfderiv v
  have h₁ := (hasMFDerivAt_id (I := 𝓘(ℝ,ℝ)) (x := t x)).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,E)) (x := t x) (p x))
  have h₁' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun a : ℝ => U (a,p x)) (t x) (1 : ℝ) =
      L (1,0) := DFunLike.congr_fun (hU.hasMFDerivAt.comp (t x) h₁).mfderiv (1 : ℝ)
  have h₂ := (hasMFDerivAt_const (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) (x := p x) (t x)).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ,E)) (x := p x))
  have h₂' (w : E) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : P => U (t x,q)) (p x) w =
      L (0,w) := DFunLike.congr_fun (hU.hasMFDerivAt.comp (p x) h₂).mfderiv w
  rw [hmain,h₁',h₂']
  let a : ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) t x v
  let b : E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p x v
  change L (a,b) = a • L (1,0) + L (0,b)
  rw [← L.map_smul,← L.map_add]
  congr 1
  ext <;> simp

#print axioms mfderiv_smoothFamily_apply
end Family

section Orbit
variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]

/-- In the actual standard circle atlas, the time curve differentiates to
the fundamental vector for the derivative of the corresponding exponential. -/
theorem mfderiv_circleOrbit_eq_fundamental
    (act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P) (p : P)
    (c : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => act.action (Circle.exp (c*t)) p) 0 (1 : ℝ) =
      act.fundamental
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
          (fun t : ℝ => Circle.exp (c*t)) 0 (1 : ℝ)) p := by
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => c*t) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => c*t)).contMDiff
  have he := (contMDiff_circleExp (m := ∞)).comp hc
  have ha := act.smooth.comp (contMDiff_id.prodMk
    (contMDiff_const : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ,E) ∞ (fun _ : Circle => p)))
  have hh := mfderiv_comp_apply_of_eq (x := (0:ℝ))
    (ha.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := (1:Circle)))
    (he.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    (show Circle.exp (c * 0) = 1 by simp) (1 : ℝ)
  exact hh

/-- The actual derivative of the time-scaled orbit at zero equals the
period-time multiple of the true radian orbit velocity. -/
theorem mfderiv_circleOrbit_scale
    (act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P) (p : P)
    (c : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => act.action (Circle.exp (c*t)) p) 0 (1 : ℝ) =
      @SMul.smul ℝ E _ c
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => act.action (Circle.exp t) p) 0 (1 : ℝ)) := by
  let u : ℝ → P := fun t => act.action (Circle.exp t) p
  have hu : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ u :=
    act.smooth.comp ((contMDiff_circleExp (m := ∞)).prodMk contMDiff_const)
  have hsb : HasFDerivAt (fun t : ℝ => c*t)
      (c • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (x := (0:ℝ))).const_mul c
  have hsm := hsb.hasMFDerivAt
  have hm := mfderiv_comp_apply_of_eq (x := (0:ℝ))
    (hu.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := (0:ℝ)))
    hsm.mdifferentiableAt (show c * 0 = 0 by simp) (1 : ℝ)
  let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) u 0
  change _ = c • L 1
  calc
    _ = L ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => c*t) 0) (1:ℝ)) := hm
    _ = L (c • (1:ℝ)) := by rw [hsm.mfderiv]; rfl
    _ = _ := L.map_smul c 1

#print axioms mfderiv_circleOrbit_eq_fundamental
#print axioms mfderiv_circleOrbit_scale
end Orbit
end CannasHarness.Smooth.Ch30Chern
