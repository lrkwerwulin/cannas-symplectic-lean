import CannasHarness.CannasSix.Ch18.PointwiseCompleteArnoldLiouvilleCounterexample

/-! Actual momentum integrable systems on arbitrary open domains in
the standard four-dimensional phase space. The ambient alternating
form is the exact form from the already verified direct model, at its
origin. Only the native open-submanifold tangent/calculus is adapted;
the form is not rebuilt or reaxiomatized. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000

noncomputable section
open Set Function Filter TopologicalSpace
open scoped ContDiff Manifold BigOperators Topology
namespace CannasHarness.Smooth.Ch18OpenDarbouxMoment

open Ch18RegularIntegralLevel

abbrev V := IntegralCoordinates 2
abbrev P := DarbouxModel 2
local notation "IP" => 𝓘(ℝ,P)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

private def seed : Ch18PointwiseComplete.S :=
  ⟨0,by change (0 : V) (0 : Fin 2) * (0 : V) (1 : Fin 2) < 1; simp⟩

private def Ω : P [⋀^Fin 2]→L[ℝ] ℝ := Ch18PointwiseComplete.symplectic.form seed
private def pL (i : Fin 2) : P →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)

abbrev direction (i : Fin 2) : P := Ch18PointwiseComplete.direction i

private theorem omega_direction (i : Fin 2) (u : P) : Ω ![direction i,u] = u.2 i := by
  have hd := (((pL i).hasFDerivAt (x := seed.val)).hasMFDerivAt.comp seed
    (Ch18PointwiseComplete.openSubtypeInclusion_hasMFDerivAt seed)).mfderiv
  have he : (pL i : P → ℝ) ∘ (Subtype.val : Ch18PointwiseComplete.S → P) = Ch18PointwiseComplete.momentum i := rfl
  rw [he] at hd
  change (show P →L[ℝ] ℝ from mfderiv IP IR (Ch18PointwiseComplete.momentum i) seed) =
    (pL i).comp (ContinuousLinearMap.id ℝ P) at hd
  rw [ContinuousLinearMap.comp_id] at hd
  change Form.eval₂ Ch18PointwiseComplete.symplectic.form seed (Ch18PointwiseComplete.direction i) u = u.2 i
  rw [← Ch18PointwiseComplete.momentum_hamiltonian i seed]
  exact (canonicalHamiltonian_pairing Ch18PointwiseComplete.symplectic _ _ _).trans
    (congrArg (fun L : P →L[ℝ] ℝ => L u) hd)

private theorem omega_nondegenerate (u : P) (h : ∀ v : P, Ω ![u,v] = 0) : u = 0 :=
  Ch18PointwiseComplete.symplectic.isSymplectic.2.2 seed u h

variable {D : Opens P}

private theorem incl_contMDiff : ContMDiff IP IP ∞ (Subtype.val : ↥D → P) :=
  contMDiff_subtype_val

private theorem incl_mfderiv (x : ↥D) :
    mfderiv IP IP (Subtype.val : ↥D → P) x = ContinuousLinearMap.id ℝ P := by
  have hd : MDifferentiableAt IP IP (Subtype.val : ↥D → P) x :=
    incl_contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv,if_pos hd,ModelWithCorners.range_eq_univ,fderivWithin_univ]
  change fderiv ℝ (fun y : P => chartAt P x.val ((chartAt P x).symm y).val)
    (chartAt P x x) = _
  have h := D.chartAt_subtype_val_symm_eventuallyEq (H := P) (x := x)
  have h' : (fun y : P => chartAt P x.val ((chartAt P x).symm y).val) =ᶠ[
      𝓝 (chartAt P x.val x.val)] id := by
    filter_upwards [h, (chartAt P x.val).open_target.mem_nhds
      ((chartAt P x.val).map_source (mem_chart_source P x.val))] with y hy hyt
    change (chartAt P x.val).symm y = ((chartAt P x).symm y).val at hy
    rw [← hy,(chartAt P x.val).right_inv hyt]
    rfl
  change fderiv ℝ _ (chartAt P x.val x.val) = _
  rw [h'.fderiv_eq,fderiv_id]

theorem openSubtypeInclusion_hasMFDerivAt (x : ↥D) :
    HasMFDerivAt IP IP (Subtype.val : ↥D → P) x (ContinuousLinearMap.id ℝ P) :=
  incl_mfderiv x ▸ (incl_contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt

private theorem inverseChart_mfderiv (x : ↥D) (y : P) (hy : y ∈ (chartAt P x).target) :
    mfderiv IP IP (chartAt P x).symm y = ContinuousLinearMap.id ℝ P := by
  let e := chartAt P x
  let A := (Subtype.val : ↥D → P)
  have h : A ∘ e.symm =ᶠ[𝓝 y] (id : P → P) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    have H := (chartAt P x.val).subtypeRestr_symm_apply (U := D) ⟨x⟩
      (y := z) (by exact hz)
    change ((Subtype.val : ↥D → P) ∘
      ((chartAt P x.val).subtypeRestr (s := D) ⟨x⟩).symm) z = z
    exact H.trans (by simp)
  have hm := mfderiv_comp y (openSubtypeInclusion_hasMFDerivAt (e.symm y)).mdifferentiableAt
    ((mdifferentiable_chart (I := IP) x).symm.mdifferentiableAt hy)
  change (show P →L[ℝ] P from mfderiv IP IP (A ∘ e.symm) y) =
    (show P →L[ℝ] P from mfderiv IP IP A (e.symm y)).comp
      (show P →L[ℝ] P from mfderiv IP IP e.symm y) at hm
  rw [incl_mfderiv,ContinuousLinearMap.id_comp] at hm
  exact hm.symm.trans ((h.mfderiv_eq (I := IP) (I' := IP)).trans (mfderiv_id (I := IP)))

private def nativeForm : Form P ↥D 2 := fun _ => Ω

private theorem nativeForm_inChart (x : ↥D) :
    EqOn (Form.inChart nativeForm x) (fun _ : P => Ω) (chartAt P x).target := by
  intro y hy
  change Ω.compContinuousLinearMap (mfderiv IP IP (chartAt P x).symm y) = Ω
  rw [inverseChart_mfderiv x y hy]
  ext v
  rfl

/-- The exact same flat Darboux form on any actual open domain. -/
def symplectic (D : Opens P) : SymplecticForm P ↥D :=
  ⟨nativeForm, by
    refine ⟨?_,?_,?_⟩
    · intro x
      exact contDiffOn_const.congr (nativeForm_inChart x)
    · intro x y hy
      have h := nativeForm_inChart x
      rw [extDerivWithin_congr h (h hy)]
      ext v
      simp [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · intro _ u hu
      exact omega_nondegenerate u hu⟩

def momentum (i : Fin 2) (x : ↥D) : ℝ := x.val.2 i

theorem momentum_contMDiff (i : Fin 2) :
    ContMDiff IP IR ∞ (momentum (D := D) i) :=
  (pL i).contDiff.contMDiff.comp incl_contMDiff

private theorem momentum_deriv (i : Fin 2) (x : ↥D) :
    mfderiv IP IR (momentum i) x = pL i := by
  have h := ((pL i).hasFDerivAt (x := x.val)).hasMFDerivAt.comp x (openSubtypeInclusion_hasMFDerivAt x)
  exact h.mfderiv.trans (ContinuousLinearMap.comp_id _)

def system (D : Opens P) : HamiltonianSystem P ↥D :=
  ⟨symplectic D,momentum 0,momentum_contMDiff 0⟩

theorem momentum_hamiltonian (i : Fin 2) (x : ↥D) :
    hamiltonianVector (symplectic D) (momentum i) x = direction i := by
  let u : P := hamiltonianVector (symplectic D) (momentum i) x
  have h (v : P) : Ω ![u,v] = Ω ![direction i,v] := by
    calc
      _ = mfderiv IP IR (momentum i) x v := canonicalHamiltonian_pairing (symplectic D) _ _ v
      _ = v.2 i := by rw [momentum_deriv]; rfl
      _ = _ := (omega_direction i v).symm
  have hz (v : P) : Ω ![u - direction i,v] = 0 := by
    change Ω.curryLeft (u - direction i) ![v] = _
    rw [map_sub]
    change Ω ![u,v] - Ω ![direction i,v] = 0
    rw [h,sub_self]
  exact sub_eq_zero.mp (omega_nondegenerate (u - direction i) hz)

theorem regular_zero (D : Opens P) : IsRegularIntegralValue (E := P) (momentum (D := D)) (0 : V) := by
  intro x _
  let snd : P →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  have hFun : (fun q : ↥D => WithLp.toLp 2 (fun i : Fin 2 => momentum i q)) =
      snd ∘ (Subtype.val : ↥D → P) := by
    funext q
    ext i
    rfl
  have h := (snd.hasFDerivAt (x := x.val)).hasMFDerivAt.comp x (openSubtypeInclusion_hasMFDerivAt x)
  rw [hFun,h.mfderiv]
  exact fun y => ⟨(0,y),rfl⟩

theorem integrable (D : Opens P) : IsIntegrableFamily (system D) momentum := by
  refine ⟨⟨0,rfl,rfl⟩,?_,momentum_contMDiff,?_,⟨univ,isOpen_univ,dense_univ,?_⟩⟩
  · simp [P,Module.finrank_prod]
  · intro i j
    funext x
    change Form.eval₂ (symplectic D).form x
      (hamiltonianVector (symplectic D) (momentum i) x)
      (hamiltonianVector (symplectic D) (momentum j) x) = 0
    rw [momentum_hamiltonian,momentum_hamiltonian]
    change Ω ![direction i,direction j] = 0
    rw [omega_direction]
    rfl
  · intro x _
    classical
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h := congrArg (fun l : P →ₗ[ℝ] ℝ => l (0,EuclideanSpace.single i 1)) ha
    fin_cases i <;> simpa [momentum_deriv,pL,smul_eq_mul,mul_ite] using h

end CannasHarness.Smooth.Ch18OpenDarbouxMoment
