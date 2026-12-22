/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Statements.Sections13
public import GrowthFragmentationArea.Statements.Section4
public import GrowthFragmentationArea.Nodes.N5bDecay
public import GrowthFragmentationArea.Nodes.N11Series
public import GrowthFragmentationArea.Nodes.N15Scaling
public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N17Canonical
public import GrowthFragmentationArea.Nodes.N13Martingale
public import GrowthFragmentationArea.Nodes.N14Conditioning
public import GrowthFragmentationArea.Nodes.N16LargeArea
public import GrowthFragmentationArea.Nodes.N12Tails
public import GrowthFragmentationArea.Nodes.N7Passage
public import GrowthFragmentationArea.Nodes.N8Moments
public import GrowthFragmentationArea.Nodes.N9Supremum
public import GrowthFragmentationArea.Nodes.N10Tail
public import GrowthFragmentationArea.Nodes.N18CanonicalArea

/-!
# The proofs

The helper module of `GrowthFragmentationArea.Results`: it imports the modules whose theorems
fill the holes of `Results` (the proof nodes), and declares no statement of its own.
-/
