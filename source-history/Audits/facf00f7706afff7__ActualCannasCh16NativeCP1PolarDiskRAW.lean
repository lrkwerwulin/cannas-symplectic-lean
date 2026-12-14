import CannasHarness.Chapter16ActualNativeCP1ProjectivePolarDisk

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Filter Set
open scoped Topology
open CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

theorem actualCannasCh16Raw_same_CP1_signed_polar_density (p : ℝ × ℝ) :
    hw12NativeCP1ProjectiveSignedPolarCoefficient p = p.1/(p.1^2+1)^2 :=
  (hw12NativeCP1ProjectiveSignedPolarCoefficient_eq p).trans (hw12CP1AmbientSignedPolarDensity_eq p)

theorem actualCannasCh16Raw_same_CP1_finite_polar_mesh (R : ℝ) :
    Tendsto (fun n : ℕ => hw12CP1SignedPolarRectangleMesh
      hw12NativeCP1ProjectiveSignedPolarCoefficient R (n+1))
      atTop (𝓝 (Real.pi * R^2/(1+R^2))) := by
  rw [add_comm (1 : ℝ) (R^2)]
  exact hw12NativeCP1ProjectiveSignedPolarRectangleMesh_tendsto R

theorem actualCannasCh16Raw_same_CP1_omitted_pole :
    (ordinaryStdChart (0 : Fin 2)).sourceᶜ =
      {(ordinaryStdChart (1 : Fin 2)).symm 0} :=
  hw12NativeCP1ZeroChart_compl

#print axioms actualCannasCh16Raw_same_CP1_signed_polar_density
#print axioms actualCannasCh16Raw_same_CP1_finite_polar_mesh
#print axioms actualCannasCh16Raw_same_CP1_omitted_pole
