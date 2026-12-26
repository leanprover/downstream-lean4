/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public section

namespace Vir.GeneratePackage

def packageMagic : String := "lean-vir-ir-package"

def currentPackageFormatVersion : Nat := 14

def currentInterfaceManifestVersion : Nat := 17

/-- Native SDK and resource producers share these runtime contract versions. -/
def currentRuntimeAbiVersion : Nat := 5

/-- Resource contract covering the client API, runtime ABI and accepted program formats.
Advance on a breaking change to any constituent contract; not an alias for runtime ABI. -/
def currentVirCompatibilityVersion : Nat := 26

def packageSetFormat : String := "lean-vir-ir-package-set"

def currentPackageSetVersion : Nat := 2

/-- Position in a generated package set, shared by its writer and readers. -/
inductive PackageSetMemberRole where
  | dependency
  | root
  deriving BEq, Inhabited

def PackageSetMemberRole.label : PackageSetMemberRole → String
  | .dependency => "dependency"
  | .root => "root"

def packageSectionDeclarations : Nat := 1
def packageSectionInitGlobals : Nat := 2
def packageSectionHostImports : Nat := 3
def packageSectionExportSummaries : Nat := 4
def packageSectionInterfaceManifest : Nat := 5
def packageSectionStrings : Nat := 6
def packageSectionNames : Nat := 7

end Vir.GeneratePackage
