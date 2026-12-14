import CannasHarness.Chapter19ActualNonaffineFirstVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! The original finite three-space particles, their true joint kinetic
differential, and the original Newton equation expressed in real covectors. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace CannasHarness.Ch19ActualFamily

abbrev Particle := EuclideanSpace ℝ (Fin 3)
abbrev Config (n : ℕ) := Fin n → Particle

private abbrev atParticle {n : ℕ} (i : Fin n) : Config n →L[ℝ] Particle :=
  ContinuousLinearMap.proj i

def oneDisplacement {n : ℕ} (i : Fin n) : Particle →L[ℝ] Config n :=
  ContinuousLinearMap.pi (fun j => if j = i then ContinuousLinearMap.id ℝ Particle else 0)

def potentialSlice {n : ℕ} (V : Config n → ℝ) (x : Config n) (i : Fin n) : Particle → ℝ :=
  fun y => V (Function.update x i y)

def particleKinetic {n : ℕ} (m : Fin n → ℝ) (v : Config n) : ℝ :=
  ∑ i, (m i / 2) * ‖v i‖ ^ 2

def particleMechanicalLagrangian {n : ℕ} (m : Fin n → ℝ) (V : Config n → ℝ)
    (z : Config n × Config n) : ℝ :=
  particleKinetic m z.2 - V z.1

def massMomentum {n : ℕ} (m : Fin n → ℝ) : Config n →L[ℝ] Config n →L[ℝ] ℝ :=
  ∑ i, m i • (((ContinuousLinearMap.compL ℝ (Config n) Particle ℝ).flip (atParticle i)).comp
    ((innerSL ℝ).comp (atParticle i)))

theorem massMomentum_apply {n : ℕ} (m : Fin n → ℝ) (v u : Config n) :
    massMomentum m v u = ∑ i, m i * ⟪v i, u i⟫_ℝ := by
  simp [massMomentum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem particleMechanicalLagrangian_smooth {n : ℕ} (m : Fin n → ℝ)
    {V : Config n → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (particleMechanicalLagrangian m V) := by
  have hKin : ContDiff ℝ ∞ (particleKinetic m) := by
    unfold particleKinetic
    exact ContDiff.sum (s := Finset.univ) (fun i _ =>
      contDiff_const.mul ((atParticle i).contDiff.norm_sq ℝ))
  exact (hKin.comp contDiff_snd).sub (hV.comp contDiff_fst)

theorem hasFDerivAt_particleKinetic {n : ℕ} (m : Fin n → ℝ) (v : Config n) :
    HasFDerivAt (particleKinetic m) (massMomentum m v) v := by
  have hi (i : Fin n) : HasFDerivAt (fun w : Config n => (m i / 2) * ‖w i‖ ^ 2)
      (m i • ((innerSL ℝ (v i)).comp (atParticle i))) v := by
    refine (((atParticle i).hasFDerivAt (x := v)).norm_sq.const_mul (m i / 2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  refine (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).congr_fderiv ?_
  ext u
  simp [massMomentum_apply]

theorem particleMechanicalLagrangian_fderiv {n : ℕ} (m : Fin n → ℝ)
    {V : Config n → ℝ} (hV : ContDiff ℝ ∞ V) (x v u w : Config n) :
    fderiv ℝ (particleMechanicalLagrangian m V) (x, v) (u, w) =
      massMomentum m v w - fderiv ℝ V x u := by
  have hs : HasFDerivAt (@Prod.snd (Config n) (Config n))
      (ContinuousLinearMap.snd ℝ (Config n) (Config n)) (x,v) := hasFDerivAt_snd
  have hf : HasFDerivAt (@Prod.fst (Config n) (Config n))
      (ContinuousLinearMap.fst ℝ (Config n) (Config n)) (x,v) := hasFDerivAt_fst
  have hv := (hasFDerivAt_particleKinetic m v).comp (x,v) hs
  have hp := ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x))
    |>.comp (x,v) hf
  have hL : HasFDerivAt (particleMechanicalLagrangian m V)
      (((massMomentum m v).comp (ContinuousLinearMap.snd ℝ (Config n) (Config n))) -
        ((fderiv ℝ V x).comp (ContinuousLinearMap.fst ℝ (Config n) (Config n)))) (x,v) :=
    hv.sub hp
  exact congrArg (fun L : (Config n × Config n) →L[ℝ] ℝ => L (u,w)) hL.fderiv

theorem potentialSlice_fderiv {n : ℕ} {V : Config n → ℝ} (hV : ContDiff ℝ ∞ V)
    (x : Config n) (i : Fin n) (u : Particle) :
    fderiv ℝ (potentialSlice V x i) (x i) u =
      fderiv ℝ V x (oneDisplacement i u) := by
  have hu : (fun y => x + oneDisplacement i (y - x i)) = Function.update x i := by
    funext y j
    by_cases h : j = i
    · subst j
      simp [oneDisplacement]
    · simp [oneDisplacement, h]
  have hd : HasFDerivAt (fun y => x + oneDisplacement i (y - x i)) (oneDisplacement i) (x i) :=
    ((oneDisplacement i).hasFDerivAt.comp (x i) ((hasFDerivAt_id (x i)).sub_const (x i))).const_add x
  have hV' : HasFDerivAt V (fderiv ℝ V x) (x + oneDisplacement i (x i - x i)) := by
    simpa only [sub_self, map_zero, add_zero] using
      ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x))
  rw [show potentialSlice V x i = V ∘ (fun y => x + oneDisplacement i (y - x i)) by
    rw [hu]; rfl, (hV'.comp (x i) hd).fderiv]
  rfl

def actualParticleNewton {n : ℕ} (m : Fin n → ℝ) (V : Config n → ℝ) (q : ℝ → Config n)
    (a b t : ℝ) : Prop :=
  ∀ (i : Fin n) (u : Particle),
    m i * ⟪derivWithin (derivWithin (fun s => q s i) (window a b)) (window a b) t, u⟫_ℝ =
      -fderiv ℝ (potentialSlice V (q t) i) (q t i) u

def particleNewtonResidual {n : ℕ} (m : Fin n → ℝ) (V : Config n → ℝ)
    (q : ℝ → Config n) (a b t : ℝ) : Config n →L[ℝ] ℝ :=
  massMomentum m (derivWithin (derivWithin q (window a b)) (window a b) t) +
    fderiv ℝ V (q t)

private theorem particle_component_deriv {n : ℕ} {q : ℝ → Config n} {a b t : ℝ}
    (hab : a < b) (hq : ContDiffOn ℝ ∞ q (window a b)) (i : Fin n) (ht : t ∈ window a b) :
    derivWithin (fun s => q s i) (window a b) t = derivWithin q (window a b) t i :=
  (((atParticle i).hasFDerivAt).comp_hasDerivWithinAt t
    ((hq.differentiableOn (by simp) t ht).hasDerivWithinAt)).derivWithin
    (uniqueDiffOn_Icc hab t ht)

theorem particle_component_second_deriv {n : ℕ} {q : ℝ → Config n} {a b t : ℝ}
    (hab : a < b) (hq : ContDiffOn ℝ ∞ q (window a b)) (i : Fin n) (ht : t ∈ window a b) :
    derivWithin (derivWithin (fun s => q s i) (window a b)) (window a b) t =
      derivWithin (derivWithin q (window a b)) (window a b) t i := by
  rw [derivWithin_congr (fun _ hs => particle_component_deriv hab hq i hs)
    (particle_component_deriv hab hq i ht)]
  exact particle_component_deriv hab (hq.derivWithin (uniqueDiffOn_Icc hab) (by simp)) i ht

private theorem momentum_one_displacement {n : ℕ} (m : Fin n → ℝ) (v : Config n)
    (i : Fin n) (u : Particle) :
    massMomentum m v (oneDisplacement i u) = m i * ⟪v i, u⟫_ℝ := by
  rw [massMomentum_apply, Finset.sum_eq_single i]
  · simp [oneDisplacement]
  · intro j _ h
    simp [oneDisplacement, h]
  · simp

private theorem sum_one_displacement {n : ℕ} (u : Config n) :
    (∑ i, oneDisplacement i (u i)) = u := by
  classical
  funext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [oneDisplacement]
  · intro i _ h
    simp [oneDisplacement, Ne.symm h]
  · simp

theorem particle_newton_iff_actual_residual {n : ℕ} (m : Fin n → ℝ) {V : Config n → ℝ}
    {q : ℝ → Config n} {a b t : ℝ} (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hq : ContDiffOn ℝ ∞ q (window a b)) (ht : t ∈ window a b) :
    actualParticleNewton m V q a b t ↔ particleNewtonResidual m V q a b t = 0 := by
  have hp (i : Fin n) (u : Particle) :
      particleNewtonResidual m V q a b t (oneDisplacement i u) =
        m i * ⟪derivWithin (derivWithin (fun s => q s i) (window a b)) (window a b) t, u⟫_ℝ +
          fderiv ℝ (potentialSlice V (q t) i) (q t i) u := by
    simp only [particleNewtonResidual, add_apply, momentum_one_displacement,
      particle_component_second_deriv hab hq i ht, potentialSlice_fderiv hV]
  constructor
  · intro h
    ext u
    have hz (i : Fin n) : particleNewtonResidual m V q a b t (oneDisplacement i (u i)) = 0 := by
      rw [hp, h i]
      ring
    change particleNewtonResidual m V q a b t u = 0
    calc
      _ = particleNewtonResidual m V q a b t (∑ i, oneDisplacement i (u i)) := by
        rw [sum_one_displacement]
      _ = 0 := by simp [map_sum, hz]
  · intro h i u
    have h' := hp i u
    rw [h, zero_apply] at h'
    linarith

#print axioms massMomentum_apply
#print axioms particleMechanicalLagrangian_smooth
#print axioms hasFDerivAt_particleKinetic
#print axioms particleMechanicalLagrangian_fderiv
#print axioms potentialSlice_fderiv
#print axioms particle_component_second_deriv
#print axioms particle_newton_iff_actual_residual

end CannasHarness.Ch19ActualFamily
