// SPDX-License-Identifier: UNLICENSED
// The types that CharterTest/ContractCommand.lean declares `external`: the emitted contract
// imports this file and does not declare them again.
pragma solidity 0.8.31;

struct Point {
    uint256 x;
    uint256 y;
}

enum Kind {
    A,
    B
}
